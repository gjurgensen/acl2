/*
  ; XDOC Documentation System for ACL2
  ; Copyright (C) 2009-2013 Centaur Technology
  ; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
  ;
  ; Contact:
  ;   Centaur Technology Formal Verification Group
  ;   7600-C N. Capital of Texas Highway, Suite 300, Austin, TX 78731, USA.
  ;   http://www.centtech.com/
  ;
  ; License: (An MIT/X11-style license)
  ;
  ;   Permission is hereby granted, free of charge, to any person obtaining a
  ;   copy of this software and associated documentation files (the "Software"),
  ;   to deal in the Software without restriction, including without limitation
  ;   the rights to use, copy, modify, merge, publish, distribute, sublicense,
  ;   and/or sell copies of the Software, and to permit persons to whom the
  ;   Software is furnished to do so, subject to the following conditions:
  ;
  ;   The above copyright notice and this permission notice shall be included in
  ;   all copies or substantial portions of the Software.
  ;
  ;   THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  ;   IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  ;   FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  ;   AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  ;   LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
  ;   FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
  ;   DEALINGS IN THE SOFTWARE.
  ;
  ; Original author: Jared Davis <jared@centtech.com>
  ; Contributing author: Grant Jurgensen <grant@kestrel.edu>
*/

// Script for the pages of an XDOC manual.  The pages work without it; it
// adds expanding and collapsing in the navigation tree, descriptions shown on
// hover, the jump-to box, math rendering, Emacs source links, the mobile menu
// button, and a button showing all subtopics in full.
//
// Data about all topics comes from xnav.js and xshort.js, which call xdocNav
// and xdocShorts below.  They are loaded with script elements, which browsers
// allow for pages opened from disk, unlike fetch.
//
// The page of the topic with key PKG____NAME is PKG/NAME.html.  All links are
// relative to the manual's directory, which a topic page names as its base.

"use strict";

const TOP_KEY = "ACL2____TOP";

// Entries [KEY, NAME, CHILDREN] from xnav.js: NAME is HTML, and CHILDREN
// lists the positions of the topic's subtopics.
let navEntries = null;
// Map from each key to the position of its entry.
let navPositions = null;
// The :short of each topic, as HTML text, by position, from xshort.js.
let shorts = null;

function xdocNav(entries) {
    navEntries = entries;
    navPositions = new Map(entries.map((entry, i) => [entry[0], i]));
}

function xdocShorts(entries) {
    shorts = entries;
}

function loadScript(src) {
    return new Promise((resolve, reject) => {
        const script = document.createElement("script");
        script.src = src;
        script.onload = () => resolve();
        script.onerror = () => reject(new Error("Could not load " + src));
        document.head.appendChild(script);
    });
}

const navLoaded = loadScript("xnav.js");
const shortsLoaded = navLoaded.then(() => loadScript("xshort.js"));


// ------------------------------------------------------------------------
// Topic keys

// The page of the topic with key KEY, relative to the manual's directory.
function keyPage(key) {
    return key.replace("____", "/") + ".html";
}

// The key of the topic a link points to, or null if it does not point to a
// topic page.
function linkKey(link) {
    const href = link.getAttribute("href") || "";
    const match = /^([A-Za-z0-9._-]+)\/([A-Za-z0-9._-]*)\.html$/.exec(href);
    return match ? match[1] + "____" + match[2] : null;
}

// The key of the topic on this page, or null.
function pageKey() {
    return document.body.dataset.key || null;
}

// The text of a topic name given as HTML.
function htmlText(html) {
    return html.replace(/&lt;/g, "<").replace(/&gt;/g, ">")
        .replace(/&quot;/g, "\"").replace(/&#39;/g, "'")
        .replace(/&amp;/g, "&");
}


// ------------------------------------------------------------------------
// Navigation tree
//
// Each node is <ul class="hindex"><li><nobr>ICON LINK</nobr></li>
// <li><ul class="hindex">CHILDREN</ul></li></ul>, where the icon is
// plus.png or minus.png for a collapsed or expanded node with children, and
// leaf.png otherwise.
//
// A page's tree shows the top topic's children, and the path from the top
// topic to the page's topic, with the topic's children.  Each node on the
// path lists only the next node on it.  In the page's HTML, the path follows
// each topic's first parent.  When the reader reaches a topic by a link in
// the tree, or in a page's list of subtopics, the tree instead shows the path
// the reader followed, which is remembered for the browser tab.

function nodeOpenHtml(position, icon) {
    const [key, name] = navEntries[position];
    return `<ul class="hindex"><li><nobr><img src="${icon}"/>`
        + `<a href="${keyPage(key)}">${name}</a></nobr></li><li><ul class="hindex">`;
}

const NODE_CLOSE_HTML = "</ul></li></ul>";

function nodeHtml(position) {
    const icon = navEntries[position][2].length > 0 ? "plus.png" : "leaf.png";
    return nodeOpenHtml(position, icon) + NODE_CLOSE_HTML;
}

// The nodes for the topics at POSITIONS[I] and after, each expanded to show
// only the next, except the last, which shows its children.
function pathNodesHtml(positions, i) {
    const children = navEntries[positions[i]][2];
    if (i === positions.length - 1) {
        return nodeOpenHtml(positions[i], children.length > 0 ? "minus.png" : "leaf.png")
            + children.map(nodeHtml).join("") + NODE_CLOSE_HTML;
    }
    return nodeOpenHtml(positions[i], "minus.png")
        + pathNodesHtml(positions, i + 1) + NODE_CLOSE_HTML;
}

// The tree showing the top topic's children and the path POSITIONS, which
// starts at the top topic.
function treeHtml(positions) {
    const next = positions.length > 1 ? positions[1] : null;
    return nodeOpenHtml(positions[0], "minus.png")
        + navEntries[positions[0]][2]
            .map(child => child === next ? pathNodesHtml(positions, 1) : nodeHtml(child))
            .join("")
        + NODE_CLOSE_HTML;
}

function nodeChildList(node) {
    return node.querySelector(":scope > li:nth-child(2) > ul.hindex");
}

function nodeLink(node) {
    return node.querySelector(":scope > li:first-child a");
}

function expandNode(icon) {
    const node = icon.closest("ul.hindex");
    const list = nodeChildList(node);
    const position = navPositions.get(linkKey(nodeLink(node)));
    if (position === undefined) {
        return;
    }
    // A node on the path lists only part of its children until expanded here,
    // which adds the rest around the nodes already listed.
    const children = navEntries[position][2];
    if (list.childElementCount !== children.length) {
        const listed = new Map(
            [...list.children].map(child => [linkKey(nodeLink(child)), child]));
        const all = document.createElement("template");
        all.innerHTML = children.map(nodeHtml).join("");
        markToggles(all.content);
        for (const child of [...all.content.children]) {
            const kept = listed.get(linkKey(nodeLink(child)));
            if (kept) {
                child.replaceWith(kept);
            }
        }
        list.replaceChildren(all.content);
    }
    list.hidden = false;
    icon.src = "minus.png";
    icon.alt = "Collapse";
}

function collapseNode(icon) {
    nodeChildList(icon.closest("ul.hindex")).hidden = true;
    icon.src = "plus.png";
    icon.alt = "Expand";
}

function isToggle(icon) {
    const src = icon.getAttribute("src");
    return src === "plus.png" || src === "minus.png";
}

// Make the expand/collapse icons under ROOT keyboard-accessible.
function markToggles(root) {
    for (const icon of root.querySelectorAll("nobr > img")) {
        if (isToggle(icon)) {
            icon.classList.add("toggle");
            icon.tabIndex = 0;
            icon.setAttribute("role", "button");
            icon.alt = icon.getAttribute("src") === "plus.png" ? "Expand" : "Collapse";
        }
    }
}

function toggleNode(icon) {
    if (icon.getAttribute("src") === "minus.png") {
        collapseNode(icon);
    } else {
        navLoaded.then(() => expandNode(icon));
    }
}

// The keys of the topics from the root of the tree down to LINK's node.
function linkPath(link) {
    const path = [];
    let node = link.closest("ul.hindex");
    while (node) {
        path.unshift(linkKey(nodeLink(node)));
        node = node.parentElement.parentElement.closest("#nav ul.hindex");
    }
    return path;
}

// Remembered paths, by the key of the topic they lead to.

const ROUTES_ITEM = "xdocRoutes";
const ROUTES_KEPT = 100;

function loadRoutes() {
    try {
        return JSON.parse(sessionStorage.getItem(ROUTES_ITEM)) || {};
    } catch (error) {
        return {};
    }
}

function rememberRoute(path) {
    try {
        const routes = loadRoutes();
        const target = path[path.length - 1];
        delete routes[target];
        routes[target] = path;
        const keys = Object.keys(routes);
        for (const old of keys.slice(0, Math.max(0, keys.length - ROUTES_KEPT))) {
            delete routes[old];
        }
        sessionStorage.setItem(ROUTES_ITEM, JSON.stringify(routes));
    } catch (error) {
        // Without storage, the tree follows first parents.
    }
}

// The positions of the topics in PATH, if it starts at the top topic, ends at
// KEY, and goes from each topic to one of its children; otherwise null.
function routePositions(path, key) {
    if (!Array.isArray(path) || path[0] !== TOP_KEY || path[path.length - 1] !== key) {
        return null;
    }
    const positions = path.map(k => navPositions.get(k));
    for (let i = 0; i < positions.length; i++) {
        if (positions[i] === undefined
            || (i > 0 && !navEntries[positions[i - 1]][2].includes(positions[i]))) {
            return null;
        }
    }
    return positions;
}

function markCurrent(nav, key) {
    let current = null;
    for (const link of nav.querySelectorAll("a")) {
        if (linkKey(link) === key) {
            link.classList.add("current");
            current = current || link;
        }
    }
    if (current) {
        current.scrollIntoView({block: "nearest"});
    }
    return current;
}

function setupNav(key) {
    const nav = document.getElementById("nav");
    if (!nav) {
        return;
    }
    markToggles(nav);
    nav.addEventListener("click", event => {
        const icon = event.target.closest("img.toggle");
        if (icon) {
            toggleNode(icon);
        }
    });
    nav.addEventListener("keydown", event => {
        const icon = event.target.closest("img.toggle");
        if (icon && (event.key === "Enter" || event.key === " ")) {
            event.preventDefault();
            toggleNode(icon);
        }
    });
    let current = markCurrent(nav, key);

    // Remember the path to a topic when the reader follows a link to it in
    // the tree, or in this page's list of subtopics.
    const remember = event => {
        const link = event.target.closest("a");
        if (!link || !linkKey(link)) {
            return;
        }
        if (link.closest("#nav")) {
            rememberRoute(linkPath(link));
        } else if (link.closest("#data dl.subtopics") && current) {
            rememberRoute(linkPath(current).concat([linkKey(link)]));
        }
    };
    document.addEventListener("click", remember);
    document.addEventListener("auxclick", remember);

    // Show the remembered path to this topic, if any.
    navLoaded.then(() => {
        const positions = routePositions(loadRoutes()[key], key);
        if (!positions || (current && linkPath(current).join(" ") === positions
                           .map(p => navEntries[p][0]).join(" "))) {
            return;
        }
        nav.innerHTML = treeHtml(positions);
        markToggles(nav);
        current = markCurrent(nav, key);
    });
}


// ------------------------------------------------------------------------
// Descriptions on hover, for links in the navigation tree and parents list

let tooltip = null;

function showTooltip(link) {
    const position = navPositions && navPositions.get(linkKey(link));
    const text = shorts && position !== undefined ? shorts[position] : "";
    if (!text) {
        return;
    }
    if (!tooltip) {
        tooltip = document.createElement("div");
        tooltip.id = "xtip";
        document.body.appendChild(tooltip);
    }
    tooltip.innerHTML = text;
    tooltip.hidden = false;
    const rect = link.getBoundingClientRect();
    const left = Math.min(rect.left, window.innerWidth - tooltip.offsetWidth - 10);
    tooltip.style.left = (window.scrollX + Math.max(0, left)) + "px";
    tooltip.style.top = (window.scrollY + rect.bottom + 4) + "px";
}

function hideTooltip() {
    if (tooltip) {
        tooltip.hidden = true;
    }
}

function setupTooltips() {
    if (window.matchMedia("(hover: none)").matches) {
        return;
    }
    const selector = "#nav a, #parents a";
    document.addEventListener("mouseover", event => {
        const link = event.target.closest(selector);
        if (link) {
            showTooltip(link);
        }
    });
    document.addEventListener("mouseout", event => {
        if (event.target.closest(selector)) {
            hideTooltip();
        }
    });
}


// ------------------------------------------------------------------------
// Matching topic names, for the jump-to box and the search page

// Lowercase text of each topic's name, by position, once xnav.js is loaded.
let lowNames = null;

// The positions of up to LIMIT topics whose names contain QUERY, ignoring
// case: exact matches first, then prefix matches, then the rest, each in the
// order of xnav.js.  With PREFIX-ONLY, only exact and prefix matches.
function nameMatches(query, limit, prefixOnly) {
    query = query.trim().toLowerCase();
    if (!query || !navEntries) {
        return [];
    }
    if (!lowNames) {
        lowNames = navEntries.map(entry => htmlText(entry[1]).toLowerCase());
    }
    const ranks = [[], [], []];
    for (let i = 0; i < lowNames.length; i++) {
        const at = lowNames[i].indexOf(query);
        const rank = at < 0 ? null : at > 0 ? 2 : lowNames[i] === query ? 0 : 1;
        if (rank !== null && ranks[rank].length < limit) {
            ranks[rank].push(i);
        }
    }
    return (prefixOnly ? ranks[0].concat(ranks[1]) : ranks.flat()).slice(0, limit);
}


// ------------------------------------------------------------------------
// Jump-to box
//
// Each suggestion shows the topic's name, :short and key, with the typed text
// highlighted.  The selected suggestion, which Enter goes to, follows the
// arrow keys and the mouse.

const JUMP_LIMIT = 20;

// Wrap each occurrence of QUERY, ignoring case, in the text under ROOT in
// <strong class="jump-highlight">.
function highlightText(root, query) {
    if (!query) {
        return;
    }
    const lowQuery = query.toLowerCase();
    const walker = document.createTreeWalker(root, NodeFilter.SHOW_TEXT);
    const nodes = [];
    while (walker.nextNode()) {
        nodes.push(walker.currentNode);
    }
    for (const node of nodes) {
        const text = node.nodeValue;
        const lowText = text.toLowerCase();
        let at = lowText.indexOf(lowQuery);
        if (at < 0) {
            continue;
        }
        const parts = document.createDocumentFragment();
        let from = 0;
        while (at >= 0) {
            parts.append(text.slice(from, at));
            const strong = document.createElement("strong");
            strong.className = "jump-highlight";
            strong.textContent = text.slice(at, at + query.length);
            parts.append(strong);
            from = at + query.length;
            at = lowText.indexOf(lowQuery, from);
        }
        parts.append(text.slice(from));
        node.replaceWith(parts);
    }
}

function setupJump() {
    const input = document.getElementById("jump");
    const form = document.getElementById("jumpform");
    if (!input || !form) {
        return;
    }
    const menu = document.createElement("ul");
    menu.className = "jump-menu";
    menu.hidden = true;
    form.appendChild(menu);

    let matches = [];
    let active = -1;

    navLoaded.then(() => {
        input.disabled = false;
        input.placeholder = "append";
    });

    function select(i) {
        active = i;
        for (const item of menu.children) {
            item.classList.toggle("active", Number(item.dataset.i) === i);
        }
    }

    function update() {
        const query = input.value.trim();
        matches = nameMatches(query, JUMP_LIMIT, false);
        menu.innerHTML = matches.map((position, i) => {
            const [key, name] = navEntries[position];
            const short = shorts ? shorts[position] : "";
            return `<li data-i="${i}"><p><b class="sf">${name}</b>`
                + (short ? " &mdash; " + short : "")
                + `<br/><tt>${key}</tt></p></li>`;
        }).join("");
        highlightText(menu, query);
        select(matches.length > 0 ? 0 : -1);
        menu.hidden = matches.length === 0;
    }

    function go(i) {
        if (i >= 0 && i < matches.length) {
            window.location.href = keyPage(navEntries[matches[i]][0]);
        }
    }

    input.addEventListener("input", update);
    input.addEventListener("keydown", event => {
        if (event.key === "ArrowDown" || event.key === "ArrowUp") {
            event.preventDefault();
            if (matches.length > 0) {
                const step = event.key === "ArrowDown" ? 1 : -1;
                select((active + step + matches.length) % matches.length);
                menu.children[active].scrollIntoView({block: "nearest"});
            }
        } else if (event.key === "Escape") {
            menu.hidden = true;
        }
    });
    form.addEventListener("submit", event => {
        event.preventDefault();
        go(active);
    });
    menu.addEventListener("mouseover", event => {
        const item = event.target.closest("li");
        if (item) {
            select(Number(item.dataset.i));
        }
    });
    menu.addEventListener("mousedown", event => {
        const item = event.target.closest("li");
        if (item) {
            event.preventDefault();
            go(Number(item.dataset.i));
        }
    });
    input.addEventListener("blur", () => { menu.hidden = true; });
    input.addEventListener("focus", () => { menu.hidden = matches.length === 0; });
}


// ------------------------------------------------------------------------
// Math, rendered with KaTeX when it is loaded

function renderMath(root) {
    if (!window.katex) {
        return;
    }
    for (const element of root.querySelectorAll(".mathblock, .mathfrag")) {
        const rendered = element.classList.contains("mathblock")
              ? "mathblockrendered" : "mathfragrendered";
        try {
            window.katex.render(element.textContent, element);
            element.className = rendered;
        } catch (error) {
            element.textContent = "{{" + error.message + "}}";
        }
    }
}


// ------------------------------------------------------------------------
// Emacs source links
//
// A source link opens an .xdoc-link file naming the symbol, which xdoc.el
// lets Emacs open at the symbol's definition.

const SRCLINK_HEADER =
      "; -*- mode: xdoc-link -*-\n"
      + "; This is an XDOC Link file.\n"
      + "; Ordinarily, you should not see this file.\n"
      + ";\n"
      + "; If you are viewing this file in a web browser, you probably\n"
      + "; have not configured your web browser to send .xdoc-link files\n"
      + "; to Emacs.\n"
      + ";\n"
      + "; If you are viewing this file in Emacs, you probably have not\n"
      + "; loaded xdoc.el from the xdoc/ directory.\n"
      + ";\n"
      + "; For more information, please see \"Emacs Links\" in the XDOC\n"
      + "; manual.\n\n";

function setupSrclinks() {
    document.addEventListener("click", event => {
        const link = event.target.closest(".srclink");
        if (link) {
            event.preventDefault();
            const name = link.dataset.srclink || link.textContent;
            window.open("data:application/x-acl2-xdoc-link;charset=utf-8,"
                        + encodeURIComponent(SRCLINK_HEADER + name));
        }
    });
}


// ------------------------------------------------------------------------
// Showing all subtopics in full
//
// The subtopics' pages are fetched, which browsers allow only for pages
// served over HTTP(S), so the button is shown only then.

async function subtopicContent(link) {
    const div = document.createElement("div");
    try {
        const response = await fetch(link.getAttribute("href"));
        const page = new DOMParser().parseFromString(await response.text(), "text/html");
        const data = page.getElementById("data");
        div.innerHTML = data ? data.innerHTML : "";
    } catch (error) {
        div.textContent = "Could not load " + link.textContent + ".";
    }
    return div;
}

function setupSubtopics() {
    const heading = document.querySelector("#data h3.subtopics");
    const list = document.querySelector("#data dl.subtopics");
    if (!heading || !list || !/^https?:$/.test(location.protocol)) {
        return;
    }
    const button = document.createElement("button");
    button.className = "subtopics-toggle";
    button.innerHTML = "<img src=\"expand_subtopics.png\" alt=\"Show all subtopics in full\"/>";
    heading.append(" ", button);
    const icon = button.firstChild;
    let full = null;

    button.addEventListener("click", async () => {
        if (full && !full.hidden) {
            full.hidden = true;
            list.hidden = false;
            icon.src = "expand_subtopics.png";
            icon.alt = "Show all subtopics in full";
            return;
        }
        if (!full) {
            full = document.createElement("div");
            full.className = "dat_long";
            list.after(full);
            const links = [...list.querySelectorAll("dt a")];
            const parts = await Promise.all(links.map(subtopicContent));
            parts.forEach((part, i) => {
                if (i > 0) {
                    full.appendChild(document.createElement("hr"));
                }
                full.appendChild(part);
            });
            renderMath(full);
        }
        full.hidden = false;
        list.hidden = true;
        icon.src = "collapse_subtopics.png";
        icon.alt = "Show only the subtopics' descriptions";
    });
}


// ------------------------------------------------------------------------
// Mobile menu button

function setupMenuButton() {
    const button = document.getElementById("menubutton");
    const left = document.getElementById("left");
    if (button && left) {
        button.addEventListener("click", () => left.classList.toggle("active"));
    }
}


function init() {
    setupNav(pageKey());
    setupTooltips();
    setupJump();
    setupSrclinks();
    setupSubtopics();
    setupMenuButton();
    renderMath(document);
}

if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", init);
} else {
    init();
}
