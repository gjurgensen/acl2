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

// The search page, which shows the results for the query in ?q=.
//
// The results are ranked by one score, from two parts: how well the topic's
// text matches the query, as scored by the Pagefind index in pagefind/ and
// divided by the best such score, so that it is between 0 and 1; plus
// NAME_EXACT_BONUS if the topic's name is the query, or NAME_PREFIX_BONUS if
// it starts with the query.  An exact name match thus always comes first.
// The candidates are Pagefind's best RESULT_LIMIT matches and up to
// RESULT_LIMIT topics whose names start with the query.
//
// Pagefind fetches its index, which browsers allow only for pages served over
// HTTP(S).  On a page opened from disk, the results are the topics whose
// names contain the query, with a note on how to search the full text.

"use strict";

const RESULT_LIMIT = 100;
const NAME_EXACT_BONUS = 2;
const NAME_PREFIX_BONUS = 0.5;

// Pagefind's ranking: no preference for short pages, and a strong preference
// for words of the query's length over longer words that start with it.
const PAGEFIND_RANKING = {pageLength: 0, termSimilarity: 5};

function resultHtml(position) {
    const [key, name] = navEntries[position];
    const short = shorts ? shorts[position] : "";
    return `<dt><a href="${keyPage(key)}">${name}</a></dt><dd>${short}</dd>`;
}

// The key of the topic page at URL, which Pagefind gives as a path ending in
// PKG/NAME.html.
function urlKey(url) {
    const [dir, file] = decodeURIComponent(url).split("/").slice(-2);
    return dir + "____" + (file.endsWith(".html") ? file.slice(0, -5) : file);
}

// Map the positions of Pagefind's best matches for QUERY to their text
// scores, divided by the best one.  Returns {scores, more}, where MORE says
// whether Pagefind found more than RESULT_LIMIT matches.
async function textScores(query) {
    const pagefind = await import("./pagefind/pagefind.js");
    await pagefind.options({ranking: PAGEFIND_RANKING});
    const results = (await pagefind.search(query)).results;
    const best = results.slice(0, RESULT_LIMIT);
    const datas = await Promise.all(best.map(result => result.data()));
    const scores = new Map();
    best.forEach((result, i) => {
        const position = navPositions.get(urlKey(datas[i].url));
        if (position !== undefined && !scores.has(position)) {
            scores.set(position, result.score / best[0].score);
        }
    });
    return {scores: scores, more: results.length > RESULT_LIMIT};
}

// The positions of the topics in TEXT-SCORES and of those whose names start
// with QUERY, by score, best first.  Returns {positions, more}.
function rankResults(query, textScores) {
    const scores = new Map(textScores);
    const lowQuery = query.toLowerCase();
    const named = nameMatches(query, RESULT_LIMIT, true);
    for (const position of named) {
        const exact = htmlText(navEntries[position][1]).toLowerCase() === lowQuery;
        scores.set(position, (scores.get(position) || 0)
                   + (exact ? NAME_EXACT_BONUS : NAME_PREFIX_BONUS));
    }
    const ranked = [...scores.keys()].sort((a, b) => scores.get(b) - scores.get(a));
    return {positions: ranked.slice(0, RESULT_LIMIT),
            more: ranked.length > RESULT_LIMIT || named.length === RESULT_LIMIT};
}

function showCount(count, more) {
    document.getElementById("search-count").innerHTML = more
        ? `Showing First <b>${count}</b> Results`
        : `<b>${count}</b> Results`;
}

async function runSearch() {
    const query = (new URLSearchParams(location.search).get("q") || "").trim();
    const heading = document.getElementById("search-query");
    const count = document.getElementById("search-count");
    const list = document.getElementById("search-results");
    const box = document.getElementById("searchbox");
    if (box) {
        box.value = query;
    }
    if (!query) {
        count.textContent = "No results (empty search)";
        return;
    }
    heading.textContent = query;
    document.title = "XDOC Search — " + query;
    count.textContent = "Searching...";
    await Promise.all([navLoaded, shortsLoaded.catch(() => {})]);

    if (!/^https?:$/.test(location.protocol)) {
        document.getElementById("search-offline").hidden = false;
        const positions = nameMatches(query, RESULT_LIMIT, false);
        list.innerHTML = positions.map(resultHtml).join("");
        showCount(positions.length, positions.length === RESULT_LIMIT);
        return;
    }

    let text = {scores: new Map(), more: false};
    try {
        text = await textScores(query);
    } catch (error) {
        document.getElementById("search-no-index").hidden = false;
    }
    const ranked = rankResults(query, text.scores);
    list.innerHTML = ranked.positions.map(resultHtml).join("");
    showCount(ranked.positions.length, text.more || ranked.more);
}

if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", runSearch);
} else {
    runSearch();
}
