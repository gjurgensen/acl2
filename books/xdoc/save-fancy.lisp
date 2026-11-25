; XDOC Documentation System for ACL2
; Copyright (C) 2009-2015 Centaur Technology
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

; save-fancy.lisp
;
; Writes an XDOC manual as a static website: a page per topic, plus the data
; and files used by the pages' scripts.

(in-package "XDOC")
(include-book "save-classic")
(include-book "importance")
(include-book "linkcheck")
(include-book "xml-to-html")
(include-book "centaur/bridge/to-json" :dir :system)
(include-book "std/strings/strnatless" :dir :system)
(include-book "oslib/copy" :dir :system)

(include-book "centaur/misc/tshell" :dir :system)

(set-state-ok t)
(program)

(defun-inline json-encode-string (x acc)
  (declare (type string x))
  (cons #\" (bridge::json-encode-str x (cons #\" acc))))

(defun short-error-xml (err)
  ;; The XML shown in place of a :short whose markup has the error ERR.
  (b* ((tmp nil)
       (tmp (str::printtree-rconcat
             "<b><color rgb='#ff0000'>Markup error in :short</color></b>
                    <code>" tmp))
       (tmp (simple-html-encode-str err 0 (length err) tmp))
       (tmp (str::printtree-rconcat "</code>" tmp)))
    (str::printtree->str tmp)))

(defun long-error-xml (err)
  ;; The XML shown in place of a :long whose markup has the error ERR.
  (b* ((tmp nil)
       (tmp (str::printtree-rconcat
             "<h3><color rgb='#ff0000'>Markup error in :long</color></h3>
                    <code>" tmp))
       (tmp (simple-html-encode-str err 0 (length err) tmp))
       (tmp (str::printtree-rconcat "</code>" tmp)))
    (str::printtree->str tmp)))

(defun short-xml-for-topic (topic xtopic state)
  ;; Returns (mv xml-string state)
  (b* ((short    (or (cdr (assoc :short topic)) ""))
       ;; (base-pkg (cdr (assoc :base-pkg topic)))
       (name     (cdr (assoc :name topic)))
       ((xtopic xtopic))
       ;; ((mv short-rchars state)
       ;;  (preprocess-main short name topics-fal nil base-pkg state nil))
       ;; (short-str (str::printtree->str short-rchars))
       ;; ((mv err &) (parse-xml short-str))
       (err xtopic.short-err)
       (short-str short)
       (- (and err
               (prog2$ (note-xdoc-error)
; See comment regarding the use of "; xdoc error" instead of "WARNING"
; in preprocess-topic (file prepare-topic.lisp).
                       (print-xdoc-error "~|~%; xdoc error: problem with :short in topic ~x0:~%~x1~%~%" (list name err)))))
       (short-str-xml (if err (short-error-xml err) short-str)))
    (mv short-str-xml state)))

(defun long-xml-for-topic (topic xtopic state)
  ;; Returns (mv xml-string state)
  (b* ((long     (or (cdr (assoc :long topic)) ""))
       ;; (base-pkg (cdr (assoc :base-pkg topic)))
       (name     (cdr (assoc :name topic)))
       ((xtopic xtopic))
       ;; ((mv long-rchars state)
       ;;  (preprocess-main long name topics-fal nil base-pkg state nil))
       ;; (long-str (str::printtree->str long-rchars))
       ;; ((mv err &) (parse-xml long-str))
       (err xtopic.long-err)
       (long-str long)
       (-
        (and err
             (prog2$ (note-xdoc-error)
; See comment regarding the use of "; xdoc error" instead of "WARNING"
; in preprocess-topic (file prepare-topic.lisp).
                     (print-xdoc-error "~|~%; xdoc error: problem with :long in topic ~x0:~%~x1~%~%" (list name err)))))
       (long-str-xml (if err (long-error-xml err) long-str)))
    (mv long-str-xml state)))


; Static pages
;
; Each topic has its own page, in a directory of the manual's directory named
; for the topic's package: the page of the topic with key PKG____NAME is
; PKG/NAME.html.  The page shows the topic's parents, :short, :long and
; subtopics, next to a navigation tree in which the top topic is expanded,
; along with the path from it to the topic.  The pages letter-A.html through
; letter-Z.html list all topics alphabetically.  index.html is the top topic's
; page, which also sends old links of the form index.html?topic=KEY to the
; topic's page.
;
; The links in all pages are relative to the manual's directory, which a topic
; page names as its base.

(defun topic-key (name)
  ;; The key of the topic NAME, which names its page.
  (str::rchars-to-string (file-name-mangle name nil)))

(defun topic-page (name)
  ;; The page of the topic NAME, relative to the manual's directory.
  (key-page (topic-key name)))

(defun topic-html-name (name base-pkg)
  ;; The topic NAME as shown relative to the package of BASE-PKG, as HTML.
  (str::rchars-to-string (sym-mangle-cap name base-pkg nil nil)))

(defun topic-own-html-name (name topics-fal)
  ;; The topic NAME as shown relative to its own base package, as HTML.
  (topic-html-name name
                   (cdr (assoc :base-pkg (cdr (hons-get name topics-fal))))))

(defun html-escape (x)
  ;; The string X with the characters special to HTML escaped.
  (str::rchars-to-string (simple-html-encode-chars (coerce x 'list) nil)))

(defun write-file-string (filename x state)
  ;; Write the string X to the file FILENAME.
  (b* (((mv channel state) (open-output-channel filename :character state))
       ((unless channel)
        (er hard? 'write-file-string "Can't open ~s0 for writing." filename)
        state)
       (state (princ$ x channel state)))
    (close-output-channel channel state)))

(defun strnat-merge-pairs (x y acc)
  ;; Merge the lists X and Y of pairs (STRING . VAL), each sorted by STRING,
  ;; after the reversed list ACC.
  (cond ((atom x) (revappend acc y))
        ((atom y) (revappend acc x))
        ((str::strnat< (car (first y)) (car (first x)))
         (strnat-merge-pairs x (rest y) (cons (first y) acc)))
        (t (strnat-merge-pairs (rest x) y (cons (first x) acc)))))

(defun strnat-sort-pairs (x)
  ;; Sort the pairs (STRING . VAL) by STRING in natural order, where runs of
  ;; digits compare as numbers: NOTE-8-9 comes before NOTE-8-10.  The sort is
  ;; stable.
  (b* ((n (len x))
       ((when (< n 2))
        x)
       (half (floor n 2)))
    (strnat-merge-pairs (strnat-sort-pairs (take half x))
                        (strnat-sort-pairs (nthcdr half x))
                        nil)))

(defun name-pairs (names)
  ;; The pairs (SYMBOL-NAME . NAME) for the symbols NAMES.
  (if (atom names)
      nil
    (cons (cons (symbol-name (first names)) (first names))
          (name-pairs (rest names)))))

(defun add-child-to-parents (child parents fal)
  (if (atom parents)
      fal
    (add-child-to-parents child (rest parents)
                          (hons-acons (first parents)
                                      (cons child
                                            (cdr (hons-get (first parents) fal)))
                                      fal))))

(defun children-fal (topics fal)
  ;; Map each topic name to the names of the topics in TOPICS that list it
  ;; as a parent.
  (b* (((when (atom topics))
        fal)
       (topic (first topics)))
    (children-fal (rest topics)
                  (add-child-to-parents (cdr (assoc :name topic))
                                        (cdr (assoc :parents topic))
                                        fal))))

(defun topic-children (name topics-fal children-fal all-topics)
  ;; The children of the topic NAME, in the order they are listed as its
  ;; subtopics: the ones named in its :suborder first, then the rest, either
  ;; in natural order by name or, if the :suborder says so, in the order they
  ;; were defined.
  (b* ((suborder (cdr (assoc :suborder (cdr (hons-get name topics-fal)))))
       ((when (suborder-indicates-chronological-p suborder))
        (apply-suborder suborder (find-children name all-topics t)))
       (children (remove-duplicates-eq (cdr (hons-get name children-fal)))))
    (apply-suborder suborder
                    (strip-cdrs (strnat-sort-pairs (name-pairs children))))))

(defun topic-path (name topics-fal acc)
  ;; The names from a root topic down to NAME, following first parents,
  ;; followed by ACC.
  (b* ((acc (cons name acc))
       (parent (first (cdr (assoc :parents (cdr (hons-get name topics-fal)))))))
    (if (or (not parent)
            (member-eq parent acc)
            (not (hons-get parent topics-fal)))
        acc
      (topic-path parent topics-fal acc))))

(defun xtopic-short-tokens (xtopic)
  ;; The tokens to show for the :short of XTOPIC.
  (b* ((err (xtopic->short-err xtopic))
       ((unless err)
        (xtopic->short-tokens xtopic))
       ((mv & tokens) (parse-xml (short-error-xml err))))
    tokens))

(defun xtopic-long-tokens (xtopic)
  ;; The tokens to show for the :long of XTOPIC.
  (b* ((err (xtopic->long-err xtopic))
       ((unless err)
        (xtopic->long-tokens xtopic))
       ((mv & tokens) (parse-xml (long-error-xml err))))
    tokens))


; Navigation tree.  A node is a list holding the topic's link, then a list of
; the nodes of its children, which is empty unless the node is expanded.

(defconst *nav-node-close* "</ul></li></ul>")

(defun nav-node-open (name icon topics-fal acc)
  (list* "</a></nobr></li><li><ul class=\"hindex\">"
         (topic-own-html-name name topics-fal)
         "\">"
         (topic-page name)
         "\"/><a href=\""
         icon
         "<ul class=\"hindex\"><li><nobr><img src=\""
         acc))

(defun nav-closed-nodes (names topics-fal children-fal acc)
  ;; Collapsed nodes for the topics NAMES.
  (b* (((when (atom names))
        acc)
       (name (first names))
       (icon (if (consp (cdr (hons-get name children-fal)))
                 "plus.png"
               "leaf.png"))
       (acc (cons *nav-node-close* (nav-node-open name icon topics-fal acc))))
    (nav-closed-nodes (rest names) topics-fal children-fal acc)))

(defun nav-path (path topics-fal children-fal all-topics acc)
  ;; Nodes for the topics PATH, each expanded to show only the next one,
  ;; except the last, which is expanded to show its children.
  (b* ((name (first path))
       ((when (atom (rest path)))
        (b* ((kids (topic-children name topics-fal children-fal all-topics))
             (acc (nav-node-open name (if kids "minus.png" "leaf.png")
                                 topics-fal acc))
             (acc (nav-closed-nodes kids topics-fal children-fal acc)))
          (cons *nav-node-close* acc)))
       (acc (nav-node-open name "minus.png" topics-fal acc))
       (acc (nav-path (rest path) topics-fal children-fal all-topics acc)))
    (cons *nav-node-close* acc)))

(defun nav-top-children (kids path topics-fal children-fal all-topics acc)
  ;; Nodes for the top topic's children KIDS, where the one that starts PATH,
  ;; if any, is expanded along PATH.
  (b* (((when (atom kids))
        acc)
       (kid (first kids))
       (acc (if (and (consp path) (eq kid (first path)))
                (nav-path path topics-fal children-fal all-topics acc)
              (nav-closed-nodes (list kid) topics-fal children-fal acc))))
    (nav-top-children (rest kids) path topics-fal children-fal all-topics acc)))

(defun page-nav (name top-kids topics-fal children-fal all-topics acc)
  ;; The navigation tree on the page of the topic NAME: the top topic,
  ;; expanded to show its children TOP-KIDS, with the path from it to NAME.
  ;; If NAME is not below the top topic, its path is shown after it.
  (b* ((path (topic-path name topics-fal nil))
       (under-top (eq (first path) 'acl2::top))
       (acc (nav-node-open 'acl2::top "minus.png" topics-fal acc))
       (acc (nav-top-children top-kids (and under-top (rest path))
                              topics-fal children-fal all-topics acc))
       (acc (cons *nav-node-close* acc)))
    (if under-top
        acc
      (nav-path path topics-fal children-fal all-topics acc))))


; Topic content

(defconst *from-dir-system* " :DIR :SYSTEM")

(defun page-from (from acc)
  ;; The paragraph saying where the topic is defined, given its :from.  A
  ;; book under the system books directory links to its source on GitHub.
  (b* ((from-html (html-escape from))
       (n (- (length from) (length *from-dir-system*)))
       ((when (equal from "Unknown"))
        (cons "<p class=\"from\">Unknown Origin</p>" acc))
       ((when (equal from "ACL2 Sources"))
        (cons "<p class=\"from\"><a href=\"https://github.com/acl2/acl2\">ACL2 Sources</a></p>"
              acc))
       ((when (and (<= 0 n)
                   (equal (subseq from n (length from)) *from-dir-system*)))
        (list* "</a></p>"
               from-html
               "\">"
               (html-escape (subseq from 0 n))
               "<p class=\"from\"><a href=\"https://github.com/acl2/acl2/tree/master/books/"
               acc)))
    (list* "</p>" from-html "<p class=\"from\">" acc)))

(defun page-basepkg (pkg acc)
  ;; The box naming the package PKG that symbols on the page are shown
  ;; relative to, unless it is ACL2.
  (if (equal pkg "ACL2")
      acc
    (b* ((pkg (html-escape pkg)))
      (list* "</b><br/>Package</div>"
             pkg
             " package.\"><b>"
             pkg
             "<div class=\"basepkg\" title=\"Symbols here are shown relative to the "
             acc))))

(defun page-parents (parents base-pkg acc)
  ;; The list of links to the topics PARENTS, named relative to BASE-PKG.
  (b* (((when (atom parents))
        acc)
       (parent (first parents))
       (acc (list* "</a></li>"
                   (topic-html-name parent base-pkg)
                   "\">"
                   (topic-page parent)
                   "<li><a href=\""
                   acc)))
    (page-parents (rest parents) base-pkg acc)))

(defun page-subtopics (kids xtopics-fal topics-fal acc)
  ;; The entries listing the topics KIDS with their :short.
  (b* (((when (atom kids))
        acc)
       (kid (first kids))
       (acc (list* "</a></dt><dd>"
                   (topic-own-html-name kid topics-fal)
                   "\">"
                   (topic-page kid)
                   "<dt><a href=\""
                   acc))
       (acc (xml-tokens-to-html
             (xtopic-short-tokens (cdr (hons-get kid xtopics-fal)))
             acc))
       (acc (cons "</dd>" acc)))
    (page-subtopics (rest kids) xtopics-fal topics-fal acc)))

(defun page-right (topic xtopic kids xtopics-fal topics-fal searchp acc)
  ;; The parents and content of the page of TOPIC, whose subtopics are KIDS.
  ;; If SEARCHP, the content is marked for the search index; the list of
  ;; subtopics never is.
  (b* ((name (cdr (assoc :name topic)))
       (base-pkg (cdr (assoc :base-pkg topic)))
       (parents (cdr (assoc :parents topic)))
       (acc (if (consp parents)
                (cons "</ul></div>"
                      (page-parents parents base-pkg
                                    (cons "<div id=\"parents\"><ul>" acc)))
              acc))
       (acc (cons (if searchp
                      "<div id=\"data\" data-pagefind-body>"
                    "<div id=\"data\">")
                  acc))
       (acc (if (eq name 'acl2::top)
                (cons "<div align=\"center\" style=\"margin-top: 1em;\"><img src=\"xdoc-logo.png\"/></div><p align=\"center\">"
                      acc)
              (b* ((acc (page-basepkg (symbol-package-name base-pkg) acc))
                   (acc (list* "</h1>" (topic-html-name name base-pkg) "<h1>"
                               acc))
                   (acc (page-from (or (cdr (assoc :from topic)) "Unknown")
                                   acc)))
                (cons "<p>" acc))))
       (acc (xml-tokens-to-html (xtopic-short-tokens xtopic) acc))
       (acc (cons "</p>" acc))
       (acc (xml-tokens-to-html (xtopic-long-tokens xtopic) acc))
       (acc (if (consp kids)
                (cons "</dl>"
                      (page-subtopics kids xtopics-fal topics-fal
                                      (cons "<h3 class=\"subtopics\" data-pagefind-ignore>Subtopics</h3><dl class=\"subtopics\" data-pagefind-ignore>"
                                            acc)))
              acc)))
    (cons "</div>" acc)))


; Page layout

(defconst *page-head-start*
  "<!DOCTYPE html>
<html lang=\"en\">
<head>
<meta charset=\"UTF-8\">
<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">
")

(defconst *page-head-base*
  ;; For a page in a directory of the manual's directory.
  "<base href=\"../\">
")

(defconst *page-head-files*
  "<link rel=\"icon\" href=\"favicon.png\">
<link rel=\"stylesheet\" href=\"lib/katex/katex.min.css\">
<link rel=\"stylesheet\" href=\"xdoc.css\">
<script defer src=\"lib/katex/katex.min.js\"></script>
<script defer src=\"xdoc.js\"></script>
")

(defconst *letters*
  (coerce "ABCDEFGHIJKLMNOPQRSTUVWXYZ" 'list))

(defun letter-page-name (c)
  (str::cat "letter-" (coerce (list c) 'string) ".html"))

(defun toolbar-letters (chars acc)
  ;; Links to the letter pages for CHARS, with a line break after M.
  (b* (((when (atom chars))
        acc)
       (c (first chars))
       (acc (list* "</a>"
                   (coerce (list c) 'string)
                   "\">"
                   (letter-page-name c)
                   "<a href=\""
                   acc))
       (acc (if (eql c #\M) (cons "<br/>" acc) acc)))
    (toolbar-letters (rest chars) acc)))

(defconst *page-toolbar*
  (str::printtree->str
   (list* "</th>
<td><form id=\"jumpform\"><label id=\"jumpmsg\" for=\"jump\">Jump to </label><input id=\"jump\" type=\"text\" placeholder=\"loading...\" disabled autocomplete=\"off\" accesskey=\"/\"/></form></td>
<td><form id=\"searchform\" action=\"search.html\" method=\"get\"><label id=\"searchmsg\" for=\"searchbox\">Search </label><input id=\"searchbox\" name=\"q\" type=\"search\" placeholder=\"files\"/></form></td>
</tr></table></div>
"
          (toolbar-letters *letters*
                           (list "<div id=\"top\"><table border=\"0\" id=\"toolbar\"><tr>
<th class=\"mobileonly\"><button id=\"menubutton\" type=\"button\"><img src=\"menu_mobile.png\" alt=\"Menu\"/></button></th>
<th class=\"desktoponly\"><a href=\"index.html\"><img class=\"toolbutton\" src=\"xdoc-home.png\" alt=\"Top\"/></a></th>
<th class=\"desktoponly\" id=\"letters\">")))))

(defconst *index-redirect-script*
  "<script>
// Send old links of the forms index.html?topic=KEY and index.html?search=TEXT
// to the topic's page and the search page.
(function () {
  var params = new URLSearchParams(window.location.search);
  var topic = params.get(\"topic\");
  var search = params.get(\"search\");
  if (topic && /^[A-Za-z0-9._-]+____[A-Za-z0-9._-]*$/.test(topic)) {
    window.location.replace(topic.replace(\"____\", \"/\") + \".html\");
  } else if (search !== null) {
    window.location.replace(\"search.html?q=\" + encodeURIComponent(search));
  }
})();
</script>
")

(defun page-html (title description head-extra key subdirp nav right)
  ;; A page titled TITLE, with the navigation tree NAV and the right-hand side
  ;; RIGHT.  DESCRIPTION, if not nil, is the page's description for search
  ;; engines, HEAD-EXTRA is added to the head, and KEY, if not nil, is the key
  ;; of the page's topic.  SUBDIRP says whether the page is in a directory of
  ;; the manual's directory, as opposed to the manual's directory itself.
  ;; TITLE is HTML text, DESCRIPTION is escaped for an HTML attribute, and all
  ;; are printtrees.
  (b* ((acc (list *page-head-files*
                  (if subdirp *page-head-base* "")
                  *page-head-start*))
       (acc (list* "</title>
" title "<title>XDOC &#8212; " acc))
       (acc (if description
                (list* "\">
" description "<meta name=\"description\" content=\"" acc)
              acc))
       (acc (cons head-extra acc))
       (acc (if key
                (list* "\">
" key "</head>
<body data-key=\"" acc)
              (cons "</head>
<body>
" acc)))
       (acc (list* "</div></div>
" nav "<div id=\"left\"><div id=\"nav\">" *page-toolbar* acc)))
    (list* "</div>
</body>
</html>
" right "<div id=\"right\">" acc)))

(defun save-topic-page (topic dir top-kids topics-fal children-fal xtopics-fal
                              all-topics state)
  ;; Write the page of TOPIC, and also index.html if it is the top topic.
  ;; Only the former is in the search index.
  (b* ((name (cdr (assoc :name topic)))
       (key (topic-key name))
       (xtopic (cdr (hons-get name xtopics-fal)))
       (kids (topic-children name topics-fal children-fal all-topics))
       (nav (page-nav name top-kids topics-fal children-fal all-topics nil))
       (short-text (str::printtree->str
                    (xml-tokens-to-html-text (xtopic-short-tokens xtopic) nil)))
       (description (html-attr-chars short-text 0 (length short-text) nil))
       (title (topic-html-name name (cdr (assoc :base-pkg topic))))
       (state (write-file-string
               (oslib::catpath dir (topic-page name))
               (str::printtree->str
                (page-html title description "" key t nav
                           (page-right topic xtopic kids xtopics-fal topics-fal
                                       t nil)))
               state)))
    (if (eq name 'acl2::top)
        (write-file-string
         (oslib::catpath dir "index.html")
         (str::printtree->str
          (page-html title description *index-redirect-script* key nil nav
                     (page-right topic xtopic kids xtopics-fal topics-fal
                                 nil nil)))
         state)
      state)))

(defconst *reserved-page-dirs*
  ;; Names, in lower case, that the directory of a package's pages must not
  ;; have: the directories of a manual's other files, and names special to
  ;; file systems.
  '("lib" "res" "pagefind" "download" "." ".."))

(defun topic-page-dirs (topics)
  ;; The directories of the pages of TOPICS, relative to the manual's
  ;; directory, with duplicates.
  (b* (((when (atom topics))
        nil)
       (page (topic-page (cdr (assoc :name (first topics)))))
       (pos (position #\/ page))
       (rest (topic-page-dirs (rest topics))))
    (if pos
        (cons (subseq page 0 pos) rest)
      rest)))

(defun make-page-dirs (subdirs dir state)
  ;; Create the directories SUBDIRS of the directory DIR.
  (b* (((when (atom subdirs))
        state)
       (subdir (first subdirs))
       ((when (member-equal (str::downcase-string subdir) *reserved-page-dirs*))
        (er hard? 'make-page-dirs
            "The topics of a package would have their pages in the directory ~
             ~s0 of the manual, whose name is used for other files."
            subdir)
        state)
       (state (oslib::mkdir! (oslib::catpath dir subdir))))
    (make-page-dirs (rest subdirs) dir state)))

(defun save-topic-pages (topics dir top-kids topics-fal children-fal xtopics-fal
                                all-topics state)
  (b* (((when (atom topics))
        state)
       (state (save-topic-page (first topics) dir top-kids topics-fal
                               children-fal xtopics-fal all-topics state)))
    (save-topic-pages (rest topics) dir top-kids topics-fal children-fal
                      xtopics-fal all-topics state)))


; Letter pages

(defun flat-pairs (topics)
  ;; The pairs (UPCASED-NAME . NAME) for the names of TOPICS.
  (if (atom topics)
      nil
    (b* ((name (cdr (assoc :name (first topics)))))
      (cons (cons (str::upcase-string (symbol-name name)) name)
            (flat-pairs (rest topics))))))

(defun flat-sections (pairs letter fal)
  ;; Map each letter to the names, reversed, in the sorted PAIRS from the
  ;; first whose name starts with that letter up to the next letter's.  Names
  ;; before the first letter go with LETTER.
  (b* (((when (atom pairs))
        fal)
       (str (car (first pairs)))
       (c (and (< 0 (length str)) (char str 0)))
       (letter (if (and c (char<= #\A c) (char<= c #\Z)) c letter)))
    (flat-sections (rest pairs) letter
                   (hons-acons letter
                               (cons (cdr (first pairs))
                                     (cdr (hons-get letter fal)))
                               fal))))

(defun letter-page-entries (names topics-fal acc)
  (b* (((when (atom names))
        acc)
       (name (first names))
       (acc (list* "</a></li>"
                   (topic-own-html-name name topics-fal)
                   "\">"
                   (topic-page name)
                   "<li><a href=\""
                   acc)))
    (letter-page-entries (rest names) topics-fal acc)))

(defun save-letter-pages (letters sections dir nav topics-fal state)
  ;; Write the page for each of LETTERS, given the SECTIONS of topic names.
  (b* (((when (atom letters))
        state)
       (letter (coerce (list (first letters)) 'string))
       (title (str::cat "Topics: " letter))
       (right (list* "</ul></div>"
                     (letter-page-entries
                      (reverse (cdr (hons-get (first letters) sections)))
                      topics-fal nil)
                     "</h1><ul>"
                     title
                     "<div id=\"data\"><h1>"
                     nil))
       (state (write-file-string
               (oslib::catpath dir (letter-page-name (first letters)))
               (str::printtree->str (page-html title nil "" nil nil nav right))
               state)))
    (save-letter-pages (rest letters) sections dir nav topics-fal state)))


; Search page
;
; The search page shows the results for the query in its URL, filled in by
; search.js, which ranks topics by how well their text matches, as scored by
; the Pagefind index in pagefind/, and by whether their names match.
; Pagefind fetches its index, which browsers allow only for pages served over
; HTTP(S); opened from disk, the page matches topic names only and says how
; to search the full text.

(defconst *search-head*
  "<script defer src=\"search.js\"></script>
")

(defconst *search-data*
  "<div id=\"data\"><h1><u id=\"search-query\"></u></h1>
<div id=\"search-offline\" hidden>
<p><b>Note:</b> only topic names are searched here.  To search the full text
of a copy of the manual on your computer, run</p>
<pre class=\"code\">python3 -m http.server --bind 127.0.0.1</pre>
<p>in the manual's directory, then open
<a href=\"http://localhost:8000/search.html\">http://localhost:8000/search.html</a>.</p>
</div>
<p id=\"search-no-index\" hidden><b>Note:</b> this manual has no full-text
search index, so only topic names are searched.</p>
<noscript><p>Search needs JavaScript.</p></noscript>
<h3 id=\"search-count\"></h3>
<dl id=\"search-results\"></dl>
</div>")

(defun save-search-page (dir nav state)
  (write-file-string (oslib::catpath dir "search.html")
                     (str::printtree->str
                      (page-html "Search" nil *search-head* nil nil nav
                                 *search-data*))
                     state))

; Navigation data
;
; The files xnav.js and xshort.js hold data about all topics, for the script
; in the pages.  xnav.js calls xdocNav with an array of entries [KEY, NAME,
; CHILDREN], where NAME is the topic's name as HTML and CHILDREN lists the
; positions of its subtopics in the array, in order.  Topics from the ACL2
; sources come first, then the others, each group ordered by name.
; xshort.js calls xdocShorts with an array of the topics' :short strings, in
; the same order, as HTML text without tags.

(defun nav-order-pairs (topics topics-fal)
  ;; The pairs (STRING . NAME) for the names of TOPICS, where sorting by
  ;; STRING gives the order of the entries in xnav.js.
  (b* (((when (atom topics))
        nil)
       (topic (first topics))
       (name (cdr (assoc :name topic)))
       (sort-string
        (str::cat (if (equal (cdr (assoc :from topic)) "ACL2 Sources") "A" "B")
                  (str::upcase-string (topic-own-html-name name topics-fal))
                  (coerce (list (code-char 1)) 'string)
                  (topic-key name))))
    (cons (cons sort-string name)
          (nav-order-pairs (rest topics) topics-fal))))

(defun position-fal (names n fal)
  ;; Map each of the NAMES to its position, starting from N.
  (if (atom names)
      fal
    (position-fal (rest names) (+ 1 n) (hons-acons (first names) n fal))))

(defun nav-positions (names position-fal acc)
  ;; The positions of NAMES, as JSON numbers separated by commas.
  (b* (((when (atom names))
        acc)
       (n (cdr (hons-get (first names) position-fal)))
       ((unless n)
        (nav-positions (rest names) position-fal acc))
       (acc (if (eql (car acc) #\[) acc (cons #\, acc))))
    (nav-positions (rest names) position-fal
                   (str::revappend-nat-to-dec-chars n acc))))

(defun nav-entries (names position-fal topics-fal children-fal all-topics acc)
  (b* (((when (atom names))
        acc)
       (name (first names))
       (acc (cons #\[ acc))
       (acc (json-encode-string (topic-key name) acc))
       (acc (cons #\, acc))
       (acc (json-encode-string (topic-own-html-name name topics-fal) acc))
       (acc (list* #\[ #\, acc))
       (acc (nav-positions (topic-children name topics-fal children-fal
                                           all-topics)
                           position-fal acc))
       (acc (list* #\Newline #\, #\] #\] acc)))
    (nav-entries (rest names) position-fal topics-fal children-fal all-topics
                 acc)))

(defun nav-shorts (names xtopics-fal acc)
  (b* (((when (atom names))
        acc)
       (xtopic (cdr (hons-get (first names) xtopics-fal)))
       (text (str::printtree->str
              (xml-tokens-to-html-text (xtopic-short-tokens xtopic) nil)))
       (acc (json-encode-string text acc))
       (acc (list* #\Newline #\, acc)))
    (nav-shorts (rest names) xtopics-fal acc)))

(defun drop-last-comma (acc)
  ;; Remove the separator ",\n" just added to ACC, if any.
  (if (and (eql (first acc) #\Newline) (eql (second acc) #\,))
      (cddr acc)
    acc))

(defun save-nav-data (topics all-topics xtopics-fal topics-fal children-fal dir
                              state)
  ;; Write xnav.js and xshort.js for TOPICS into the directory DIR.
  (b* ((names (strip-cdrs (strnat-sort-pairs (nav-order-pairs topics topics-fal))))
       (position-fal (position-fal names 0 nil))
       (nav (nav-entries names position-fal topics-fal children-fal all-topics
                         (list #\Newline #\[ #\( "xdocNav")))
       (nav (list* #\Newline #\; #\) #\] (drop-last-comma nav)))
       (state (write-file-string (oslib::catpath dir "xnav.js")
                                 (str::printtree->str nav) state))
       (shorts (nav-shorts names xtopics-fal
                           (list #\Newline #\[ #\( "xdocShorts")))
       (shorts (list* #\Newline #\; #\) #\] (drop-last-comma shorts)))
       (state (write-file-string (oslib::catpath dir "xshort.js")
                                 (str::printtree->str shorts) state))
       (- (fast-alist-free position-fal)))
    state))

(defun save-pages (topics all-topics xtopics-fal dir state)
  ;; Write the topic pages, letter pages, index.html, search page and
  ;; navigation data for TOPICS, whose parsed markup is in XTOPICS-FAL, into
  ;; the directory DIR.  TOPICS has one entry per topic.  ALL-TOPICS is the
  ;; list of topics most recent first, from which the subtopics of a topic
  ;; with a chronological :suborder are taken.
  (b* ((topics-fal (topics-fal topics))
       (children-fal (children-fal topics nil))
       (top-kids (topic-children 'acl2::top topics-fal children-fal all-topics))
       (state (make-page-dirs (mergesort (topic-page-dirs topics)) dir state))
       (state (save-topic-pages topics dir top-kids topics-fal children-fal
                                xtopics-fal all-topics state))
       (sections (flat-sections (strnat-sort-pairs (flat-pairs topics)) #\A nil))
       (nav (page-nav 'acl2::top top-kids topics-fal children-fal all-topics nil))
       (state (save-letter-pages *letters* sections dir nav topics-fal state))
       (state (save-search-page dir nav state))
       (state (save-nav-data topics all-topics xtopics-fal topics-fal children-fal
                             dir state))
       (- (fast-alist-free topics-fal))
       (- (fast-alist-free children-fal))
       (- (fast-alist-free sections)))
    state))

(defun save-json-files (topics dir error-on-undefined-parents error-on-missing-parents state)
  ;; Write the pages and data files of the manual of TOPICS into DIR, and the
  ;; link check, linkcheck.html.
  (b* ((topics0 (force-missing-parents
                 (maybe-add-top-topic
                  (normalize-parents-list
                    (clean-topics topics)))
                 error-on-missing-parents
                 nil))

       (prev-event-table-binding
        ;; save the previous binding (or lack) of xdoc-get-event-table, set it
        ;; to one generated from the current world, and restore at the end
        (and (acl2::f-boundp-global 'xdoc-get-event-table state)
              (list (f-get-global 'xdoc-get-event-table state))))
       (state (f-put-global 'xdoc-get-event-table (make-get-event*-table (w state) nil) state))

       (topics-fal (time$ (topics-fal topics0)))

       (- (cw "; Preprocessing ~x0 topics.~%" (len topics0)))
       ((mv preproc-topics state) (time$ (preprocess-transform-topics topics0 topics-fal state)
                              :msg "; Preprocessing: ~st sec, ~sa bytes.~%"))

       (- (cw "; XML parsing preprocessed topics.~%"))
       ((mv xtopics state) (time$ (xtopics-from-topics preproc-topics state)
                                  :msg "; XML parsing: ~st sec, ~sa bytes.~%"))

       ((mv ordered-topics ?sitemap state)
        (time$ (order-topics-by-importance preproc-topics xtopics state)
               :msg "; Importance sorting topics: ~st sec, ~sa bytes.~%"
               :mintime 1/2))

       ;; (smfile (oslib::catpath dir "sitemap.xml"))
       ;; ((mv channel state) (open-output-channel smfile :character state))
       ;; (state (princ$ sitemap channel state))
       ;; (state (close-output-channel channel state))

       (state (write-file-string (oslib::catpath dir "linkcheck.html")
                                 (linkcheck xtopics) state))

       (xtopics-fal (time$ (xtopics-fal xtopics)))

       (- (cw "; Writing pages for ~x0 topics.~%" (len ordered-topics)))
       (state (time$ (save-pages ordered-topics preproc-topics xtopics-fal dir
                                 state)
                     :msg "; Writing pages: ~st sec, ~sa bytes.~%"))

       (undefined-parent-info (undefined-parent-info topics topics-fal nil))


        (- (fast-alist-free (@ xdoc-get-event-table)))
        (state (if prev-event-table-binding
                   (f-put-global 'xdoc-get-event-table (car prev-event-table-binding) state)
                 (makunbound-global 'xdoc-get-event-table state))))

    (or (not undefined-parent-info)
        (not error-on-undefined-parents)
        (er hard? 'save-json-files "Found topics with undefined parents:~%~x0" undefined-parent-info))

    (fast-alist-free topics-fal)
    state))

(defun copy-resource-dirs (resdir              ;; path to new-manual/res
                           resource-dirs-alist ;; alist created by add-resource-directory
                           state)
  (b* (((when (atom resource-dirs-alist))
        state)
       ((cons dirname source-path) (car resource-dirs-alist))
       (target-path (oslib::catpath resdir dirname))
       (- (cw ";; Copying ~s0 --> ~s1.~%" source-path target-path))
       (state       (oslib::copy! source-path target-path :recursive t)))
    (copy-resource-dirs resdir (cdr resource-dirs-alist) state)))

(defun prepare-fancy-dir (dir logo-image state)
  (b* (((unless (stringp dir))
        (er hard? 'prepare-fancy-dir "Dir must be a string, but is: ~x0.~%" dir)
        state)

       (dir-system     (acl2::system-books-dir state))
       (xdoc-dir       (oslib::catpath dir-system "xdoc"))
       (xdoc/fancy     (oslib::catpath xdoc-dir "fancy"))

       (- (cw "; Preparing directory ~s0.~%" dir))
       (state (time$ (oslib::rmtree! dir)
                     :msg ";; Removing old directory: ~st sec, ~sa bytes.~%"))

       (state (time$ (oslib::copy! xdoc/fancy dir :recursive t)
                     :msg ";; Copying xdoc/fancy files: ~st sec, ~sa bytes.~%"))

       (state (if (not logo-image)
                  state
                (time$ (b* ((dir/xdoc-logo.png (oslib::catpath dir "xdoc-logo.png"))
                            ((mv error state)
                             (oslib::copy-file logo-image dir/xdoc-logo.png
                                               :overwrite t))
                            ((when error)
                             (er hard? 'prepare-fancy-dir
                                 "Error copying logo image: ~@0" error)
                             state))
                         state)
                       :msg ";; Installing custom logo: ~st sec, ~sa bytes.~%")))

       (- (cw "; Copying resource directories.~%"))
       (resdir              (oslib::catpath dir "res"))
       (resource-dirs-alist (cdr (assoc 'resource-dirs (table-alist 'xdoc (w state)))))
       (state               (time$ (copy-resource-dirs resdir resource-dirs-alist state)
                                   :msg ";; Copying resource directories: ~st sec, ~sa bytes.~%")))

    state))

(defttag :xdoc) ; for sys-call+ call below

(defun run-fancy-zip (dir state)
  (b* ((- (cw "; XDOC: Running zip.sh to create download/ directory.~%"))
       ;; We formerly used oslib::catpath here.  However, David Rager reported
       ;; (2014-06-24) that this caused failures when using directories such as
       ;; "~/public_html", because the ~ doesn't get wildcard expanded in all
       ;; Lisps, e.g., CCL.  So, we now use ACL2's extend-pathname, since it
       ;; gets rid of the ~ characters.
       (dir-fix (acl2::extend-pathname dir "." state))
       (zip.sh  (acl2::extend-pathname dir-fix "zip.sh" state))
       (cmd (string-append "sh "
             (string-append zip.sh
              (string-append " " dir-fix))))
       ((mv exit-status lines state)
        (time$ (acl2::tshell-call cmd :print t)
               :msg "; XDOC zip.sh: ~st sec, ~sa bytes.~%"))
       ((unless (equal exit-status 0))
        (acl2::warning$ 'run-fancy-zip "run-fancy-zip"
                        "zip.sh failed to create a zip file for directory ~x0 ~
                         (exit code ~x1).  ~x2."
                        dir-fix exit-status lines)))
    state))

; The check done by check-xdoc-topics (and addition of functions below to
; support it) was added by Matt K. in November 2019, to ease debugging of the
; case that a non-standard character in the :long string can cause there to be
; an empty page in the web-based manual.  (This actually happened when a stray
; control-P wound up in the documentation for defstobj.)  Note that this check
; is probably not complete, for example since preprocessing has not yet been
; applied to the given topics.  Rather than try to get a clearer understanding
; of the generation of web pages from xdoc source, I'm taking this conservative
; approach.  Our first implementation did not allow tabs, but that uncovered 23
; violations in the acl2+books manual, so for now at least we'll allow tabs.

(defun standard+-string-p1 (x n)
; Based on standard-string-p1 in the ACL2 source code.
  (declare (xargs :guard (and (stringp x)
                              (natp n)
                              (<= n (length x)))))
  (cond ((zp n) t)
        (t (let ((n (1- n)))
             (and (or (standard-char-p (char x n))
                      (eql (char x n) #\Tab))
                  (standard+-string-p1 x n))))))

(defun standard+-string-p (x)
  (declare (xargs :guard (stringp x)))
  (standard+-string-p1 x (length x)))

(defun non-standard+-char-position1 (x n)
; Based on standard-string-p1 in the ACL2 source code.
  (declare (xargs :guard (and (stringp x)
                              (natp n)
                              (<= n (length x)))))
  (cond ((zp n) nil)
        (t (let ((n (1- n)))
             (if (or (standard-char-p (char x n))
                     (eql x #\Tab))
                 (non-standard+-char-position1 x n)
               n)))))

(defun non-standard+-char-position (x)
  (declare (xargs :guard (stringp x)))
  (non-standard+-char-position1 x (length x)))

(defun check-xdoc-topics (topics msg-list)
  (cond
   ((endp topics)
    (cond
     (msg-list (xdoc-error "~*1"
                   'check-xdoc-topics
                   `("impossible"             ; when nothing to print
                     "~@*."                   ; the last element
                     "~@*; and~|~%"           ; the 2nd to last element
                     "~@*;~|~%"               ; all other elements
                     ,msg-list)))
     (t nil)))
   (t
    (check-xdoc-topics
     (cdr topics)
     (let* ((topic (car topics))
            (ap (alistp (car topics)))
            (short (and ap (cdr (assoc-eq :short topic))))
            (long (and ap (cdr (assoc-eq :long topic)))))
       (cond
        ((not ap) ; impossible?
         (cons (msg "Topic is not an alist: ~x0"
                    topic)
               msg-list))
        (t
         (let* ((msg-list
                 (cond
                  ((and short
                        (not (standard+-string-p short)))
                   (let ((posn (non-standard+-char-position short)))
                     (cons (msg "Found non-standard character, ~x0, in the ~
                                 :short string of the topic named ~x1, at ~
                                 position ~x2"
                                (char short posn)
                                (cdr (assoc-eq :name topic))
                                posn)
                           msg-list)))
                  (t msg-list)))
                (msg-list
                 (cond
                  ((and long
                        (not (standard+-string-p long)))
                   (let ((posn (non-standard+-char-position long)))
                     (cons (msg "Found non-standard character, ~x0, in the ~
                                 :long string of the topic named ~x1, at ~
                                 position ~x2"
                                (char long posn)
                                (cdr (assoc-eq :name topic))
                                posn)
                           msg-list)))
                  (t msg-list))))
           msg-list))))))))

(defconst *pagefind-tested-version* "1.6.0")

(defun pagefind-version-supported-p (version)
  ;; Whether the Pagefind version string VERSION, e.g., "1.6.0", is at least
  ;; 1.5 and below 2.0.  The search page uses the ranking options of Pagefind
  ;; 1.x, and its ranking was tuned with Pagefind 1.5's revised ranking.
  (b* ((parts (str::strsplit version #\.))
       (major (str::strval (or (first parts) "")))
       (minor (str::strval (or (second parts) ""))))
    (and (eql major 1)
         (natp minor)
         (<= 5 minor))))

(defun run-pagefind (dir state)
  ;; Build the search index of the manual in DIR, in DIR/pagefind, with the
  ;; pagefind program (https://pagefind.app).  If pagefind is not installed,
  ;; the manual has no search index.
  (b* ((dir-fix (acl2::extend-pathname dir "." state))
       ((mv exit-status & state)
        (acl2::tshell-call "command -v pagefind" :print nil :save nil))
       ((unless (equal exit-status 0))
        (cw "; XDOC: pagefind is not installed, so the manual will have no ~
             search index.~%")
        state)
       ((mv & lines state)
        (acl2::tshell-call "pagefind --version" :print nil))
       ;; The output is, e.g., "pagefind 1.6.0".
       (version (or (car (last (str::strsplit (or (first lines) "") #\Space)))
                    ""))
       (- (or (pagefind-version-supported-p version)
              (cw "; XDOC warning: pagefind reports version ~s0, but the ~
                   search page needs Pagefind 1.x from 1.5 on, and was tested ~
                   with ~s1.  Search may not work in this manual.~%"
                  version *pagefind-tested-version*)))
       (- (cw "; XDOC: Running pagefind to build the search index.~%"))
       ((mv exit-status lines state)
        (time$ (acl2::tshell-call (str::cat "pagefind --site '" dir-fix "'")
                                  :print t)
               :msg "; XDOC pagefind: ~st sec, ~sa bytes.~%"))
       ((unless (equal exit-status 0))
        (acl2::warning$ 'run-pagefind "run-pagefind"
                        "pagefind failed to build the search index for ~
                         directory ~x0 (exit code ~x1).  ~x2."
                        dir-fix exit-status lines)))
    state))

(defun save-fancy (all-topics dir zip-p logo-image broken-links-limit error-on-undefined-parents error-on-missing-parents state)
  (prog2$
   (check-xdoc-topics all-topics nil)
   (b* ((state (f-put-global 'broken-links-limit broken-links-limit state))
        (state (prepare-fancy-dir dir logo-image state))
        (state (save-json-files all-topics dir error-on-undefined-parents error-on-missing-parents state))
        (state (run-pagefind dir state))
        (state (if zip-p
                   (run-fancy-zip dir state)
                 state)))
     state)))
