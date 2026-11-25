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

(in-package "XDOC")

(include-book "parse-xml")
(set-state-ok t)
(program)

; Conversion of XDOC markup to HTML.
;
; The input is preprocessed XDOC markup, e.g., a topic's :short or :long
; string, as tokens from parse-xml.  The output is the HTML for the topic's
; web page, as a printtree.
;
; A link to a topic points to that topic's page, which for the key PKG____NAME
; is PKG/NAME.html.  Links to pages and to the res/ directory of images are
; relative to the manual's directory.
;
; Outside verbatim text (the contents of <code>, <tt>, <v>, <math> and
; <mathfrag>), the ASCII quote characters become typographic quotes: `` and ''
; become left and right double quotes, and ` and ' become left and right
; single quotes.
;
; Tags not handled below are dropped, keeping their contents, and so are the
; attributes of the tags that map to fixed HTML.

(defconst *html-verbatim-tags*
  '("code" "tt" "v" "math" "mathfrag"))

(defconst *html-fixed-tags*
  ;; Entries (NAME OPEN . CLOSE): the HTML that replaces <NAME> and </NAME>.
  '(("p"          "<p>"          . "</p>")
    ("blockquote" "<blockquote>" . "</blockquote>")
    ("b"          "<b>"          . "</b>")
    ("i"          "<i>"          . "</i>")
    ("u"          "<u>"          . "</u>")
    ("ul"         "<ul>"         . "</ul>")
    ("ol"         "<ol>"         . "</ol>")
    ("li"         "<li>"         . "</li>")
    ("dl"         "<dl>"         . "</dl>")
    ("dt"         "<dt>"         . "</dt>")
    ("dd"         "<dd>"         . "</dd>")
    ("h1"         "<h1>"         . "</h1>")
    ("h2"         "<h2>"         . "</h2>")
    ("h3"         "<h3>"         . "</h3>")
    ("h4"         "<h4>"         . "</h4>")
    ("h5"         "<h5>"         . "</h5>")
    ("table"      "<table class=\"xtable\">" . "</table>")
    ("tr"         "<tr>"         . "</tr>")
    ("th"         "<th>"         . "</th>")
    ("td"         "<td>"         . "</td>")
    ("code"       "<pre class=\"code\">"  . "</pre>")
    ("box"        "<div class=\"box\">"   . "</div>")
    ("sf"         "<span class=\"sf\">"   . "</span>")
    ("v"          "<span class=\"v\">"    . "</span>")
    ("tt"         "<span class=\"tt\">"   . "</span>")
    ("br"         ""             . "<br/>")
    ;; Symbolic test vectors
    ("stv"        "<table class=\"stv\" cellspacing=\"0\" cellpadding=\"2\">"
                  . "</table>")
    ("stv_labels" "<tr class=\"stv_labels\">" . "</tr>")
    ("stv_name"   "<th class=\"stv_name\">"   . "</th>")
    ("stv_entry"  "<td class=\"stv_entry\">"  . "</td>")
    ("stv_label"  "<th class=\"stv_label\">"  . "</th>")))

(defconst *html-stv-sections*
  ;; Entries (NAME . CLASS): within the symbolic test vector section NAME, each
  ;; <stv_line> becomes a table row of class CLASS.  Anything else directly in
  ;; the section is dropped.
  '(("stv_inputs"    . "stv_input_line")
    ("stv_outputs"   . "stv_output_line")
    ("stv_internals" . "stv_internal_line")
    ("stv_overrides" . "stv_override_line")))

(defun key-page (key)
  ;; The page of the topic whose key is KEY, relative to the manual's
  ;; directory: PKG/NAME.html for the key PKG____NAME.
  (b* ((pos (str::strpos "____" key))
       ((unless pos)
        (str::cat key ".html")))
    (str::cat (subseq key 0 pos) "/" (subseq key (+ 4 pos) nil) ".html")))

(defun html-entity-strings-fal (entity-info fal)
  ;; Map the keyword of each entity in ENTITY-INFO that is not one of XML's
  ;; built-in entities to its numeric character reference, e.g., &#8212;.
  (b* (((when (atom entity-info))
        fal)
       (entry (first entity-info))
       (code (third entry))
       (fal (if (natp code)
                (hons-acons (keyword-from-entity-string (first entry))
                            (str::cat "&#" (str::nat-to-dec-string code) ";")
                            fal)
              fal)))
    (html-entity-strings-fal (rest entity-info) fal)))

(defconst *html-entity-strings-fal*
  (html-entity-strings-fal *entity-info* nil))


; Typographic quotes.  While text is added, a quote character whose successor
; has not been seen yet is held as "pending", so that a pair of quote
; characters split across tokens still becomes one double quote.

(defun html-single-quote (c)
  (if (eql c #\`) "&#8216;" "&#8217;"))

(defun html-double-quote (c)
  (if (eql c #\`) "&#8220;" "&#8221;"))

(defun html-flush-quote (pend acc)
  ;; Add the pending quote character PEND, if any, as a single quote.
  (if pend
      (cons (html-single-quote pend) acc)
    acc))

(defun html-add-quote (c pend acc)
  ;; Add the quote character C, given the pending quote character PEND.
  ;; Returns (mv pend acc).
  (if (eql pend c)
      (mv nil (cons (html-double-quote c) acc))
    (mv c (html-flush-quote pend acc))))

(defun html-next-quote (x n xl)
  ;; The index of the first ` or ' in X at or after N, or nil.
  (cond ((>= n xl) nil)
        ((member (char x n) '(#\` #\')) n)
        (t (html-next-quote x (+ 1 n) xl))))

(defun html-quote-text (x n xl pend acc)
  ;; Add characters N through XL-1 of the string X, making typographic quotes.
  ;; Returns (mv pend acc).
  (b* (((when (>= n xl))
        (mv pend acc))
       (q (html-next-quote x n xl))
       ((unless q)
        (mv nil (cons (if (eql n 0) x (subseq x n xl))
                      (html-flush-quote pend acc))))
       ((mv pend acc)
        (if (< n q)
            (mv nil (cons (subseq x n q) (html-flush-quote pend acc)))
          (mv pend acc)))
       ((mv pend acc) (html-add-quote (char x q) pend acc)))
    (html-quote-text x (+ 1 q) xl pend acc)))


; Text and entities.  Text tokens from parse-xml contain no <, > or &.

(defun html-text (x verbatimp pend acc)
  ;; Add the text X.  Returns (mv pend acc).
  (if verbatimp
      (mv nil (cons x (html-flush-quote pend acc)))
    (html-quote-text x 0 (length x) pend acc)))

(defun html-entity (type verbatimp pend acc)
  ;; Add the entity whose keyword is TYPE.  Returns (mv pend acc).
  (b* (((when (and (eq type :apos) (not verbatimp)))
        (html-add-quote #\' pend acc))
       (str (case type
              (:amp  "&amp;")
              (:lt   "&lt;")
              (:gt   "&gt;")
              (:quot "&quot;")
              (:apos "'")
              (otherwise (cdr (hons-get type *html-entity-strings-fal*))))))
    (mv nil (cons str (html-flush-quote pend acc)))))

(defun html-attr-chars (x n xl acc)
  ;; Add characters N through XL-1 of the attribute value X, escaping " and <.
  ;; Entity references, such as &amp;, are copied as they are.
  (b* (((when (>= n xl))
        acc)
       (c (char x n))
       (acc (case c
              (#\" (cons "&quot;" acc))
              (#\< (cons "&lt;" acc))
              (otherwise (cons c acc)))))
    (html-attr-chars x (+ 1 n) xl acc)))

(defun html-attr (name atts acc)
  ;; Add the value of the attribute NAME in the attribute alist ATTS, escaped
  ;; for a double-quoted HTML attribute.
  (b* ((val (cdr (assoc-equal name atts)))
       ((unless (stringp val))
        acc))
    (html-attr-chars val 0 (length val) acc)))


; Walking tokens.  The functions below that stop at the close of the
; current tag take tokens just after its open tag, and track the nesting depth
; of the tags they pass, which parse-xml guarantees are balanced.

(defun html-skip (x depth)
  ;; The tokens after the close of the current tag.
  (b* (((when (atom x))
        nil)
       (tok (first x))
       ((when (opentok-p tok))
        (html-skip (rest x) (+ 1 depth)))
       ((when (closetok-p tok))
        (if (zp depth)
            (rest x)
          (html-skip (rest x) (- depth 1)))))
    (html-skip (rest x) depth)))

(defun html-text-only (x depth verbatimp pend acc)
  ;; Add the text up to the close of the current tag, dropping any tags in it.
  ;; Returns (mv rest pend acc), where REST is the tokens after the close.
  (b* (((when (atom x))
        (mv nil pend acc))
       (tok (first x))
       ((when (opentok-p tok))
        (html-text-only (rest x) (+ 1 depth) verbatimp pend acc))
       ((when (closetok-p tok))
        (if (zp depth)
            (mv (rest x) pend acc)
          (html-text-only (rest x) (- depth 1) verbatimp pend acc)))
       ((mv pend acc)
        (if (texttok-p tok)
            (html-text (texttok-text tok) verbatimp pend acc)
          (html-entity (entitytok-type tok) verbatimp pend acc))))
    (html-text-only (rest x) depth verbatimp pend acc)))

(defun html-raw-text (x depth acc)
  ;; The text up to the close of the current tag, with entities as written,
  ;; as a reversed list of strings.
  (b* (((when (atom x))
        acc)
       (tok (first x))
       ((when (opentok-p tok))
        (html-raw-text (rest x) (+ 1 depth) acc))
       ((when (closetok-p tok))
        (if (zp depth)
            acc
          (html-raw-text (rest x) (- depth 1) acc)))
       (str (if (texttok-p tok)
                (texttok-text tok)
              (entitytok-as-entity tok))))
    (html-raw-text (rest x) depth (cons str acc))))

(defun html-close-string (name parent)
  ;; The HTML for </NAME>, where PARENT is the name of the enclosing tag, or
  ;; nil if NAME is a dropped tag.
  (b* (((when (member-equal name '("see" "srclink")))
        "</a>")
       ((when (equal name "color"))
        "</span>")
       (fixed (assoc-equal name *html-fixed-tags*))
       ((when fixed)
        (cddr fixed))
       ((when (and (equal name "stv_line")
                   (assoc-equal parent *html-stv-sections*)))
        "</tr>"))
    nil))

(defun html-tokens (x stack pend acc)
  ;; Add the HTML for the tokens X.  STACK holds the names of the open tags,
  ;; innermost first, and PEND is the pending quote character, if any.
  (b* (((when (atom x))
        (html-flush-quote pend acc))
       (tok (first x))
       (verbatimp (intersectp-equal stack *html-verbatim-tags*))
       (stv-section (assoc-equal (first stack) *html-stv-sections*))
       ((when (or (texttok-p tok) (entitytok-p tok)))
        (b* (((when stv-section)
              (html-tokens (rest x) stack pend acc))
             ((mv pend acc)
              (if (texttok-p tok)
                  (html-text (texttok-text tok) verbatimp pend acc)
                (html-entity (entitytok-type tok) verbatimp pend acc))))
          (html-tokens (rest x) stack pend acc)))
       ((when (closetok-p tok))
        (b* ((stack (rest stack))
             (str (html-close-string (closetok-name tok) (first stack)))
             ((unless str)
              (html-tokens (rest x) stack pend acc)))
          (html-tokens (rest x) stack nil
                       (cons str (html-flush-quote pend acc)))))
       ;; An open tag.
       (name (opentok-name tok))
       (atts (opentok-atts tok))
       ((when (and stv-section (not (equal name "stv_line"))))
        (html-tokens (html-skip (rest x) 0) stack pend acc))
       (stack+ (cons name stack))
       ((when (equal name "see"))
        (b* ((key (cdr (assoc-equal "topic" atts)))
             (page (if (stringp key) (key-page key) ""))
             (acc (cons "<a href=\"" (html-flush-quote pend acc)))
             (acc (html-attr-chars page 0 (length page) acc))
             (acc (cons "\">" acc)))
          (html-tokens (rest x) stack+ nil acc)))
       ((when (equal name "srclink"))
        (b* ((text (str::fast-string-append-lst
                    (reverse (html-raw-text (rest x) 0 nil))))
             (acc (cons "<a class=\"srclink\" title=\"Find-Tag in Emacs\" data-srclink=\""
                        (html-flush-quote pend acc)))
             (acc (html-attr-chars text 0 (length text) acc))
             (acc (cons "\">" acc)))
          (html-tokens (rest x) stack+ nil acc)))
       ((when (equal name "color"))
        (b* ((acc (cons "<span style=\"color: " (html-flush-quote pend acc)))
             (acc (html-attr "rgb" atts acc))
             (acc (cons "\">" acc)))
          (html-tokens (rest x) stack+ nil acc)))
       ((when (equal name "a"))
        (b* ((acc (cons "<a href=\"" (html-flush-quote pend acc)))
             (acc (html-attr "href" atts acc))
             (acc (cons "\" target=\"_blank\"><span class=\"nobr\">" acc))
             ((mv rest pend acc) (html-text-only (rest x) 0 verbatimp nil acc))
             (acc (cons "<img src=\"Icon_External_Link.png\" title=\"External link to "
                        (html-flush-quote pend acc)))
             (acc (html-attr "href" atts acc))
             (acc (cons "\"/></span></a>" acc)))
          (html-tokens rest stack nil acc)))
       ((when (member-equal name '("math" "mathfrag")))
        (b* ((acc (cons (if (equal name "math")
                            "<div class=\"mathblock\">"
                          "<span class=\"mathfrag\">")
                        (html-flush-quote pend acc)))
             ((mv rest & acc) (html-text-only (rest x) 0 t nil acc))
             (acc (cons (if (equal name "math") "</div>" "</span>") acc)))
          (html-tokens rest stack nil acc)))
       ((when (member-equal name '("img" "icon")))
        (b* ((acc (cons (if (equal name "img")
                            "<div class=\"ximg\"><img src=\"./"
                          "<img src=\"./")
                        (html-flush-quote pend acc)))
             (acc (html-attr "src" atts acc))
             (acc (cons (if (equal name "img") "\"/></div>" "\"/>") acc)))
          (html-tokens (html-skip (rest x) 0) stack nil acc)))
       (fixed (assoc-equal name *html-fixed-tags*))
       ((when fixed)
        (html-tokens (rest x) stack+ nil
                     (cons (cadr fixed) (html-flush-quote pend acc))))
       ((when stv-section)
        ;; A <stv_line> in a section.
        (b* ((acc (cons "<tr class=\"" (html-flush-quote pend acc)))
             (acc (cons (cdr stv-section) acc))
             (acc (cons "\">" acc)))
          (html-tokens (rest x) stack+ nil acc))))
    ;; A dropped tag.
    (html-tokens (rest x) stack+ pend acc)))

(defun xml-tokens-to-html (x acc)
  ;; Add to the printtree ACC the HTML for the XDOC tokens X.
  (html-tokens x nil nil acc))

(defun xml-tokens-to-html-text (x acc)
  ;; Add to the printtree ACC the text of the XDOC tokens X, without tags, as
  ;; HTML text.
  (mv-let (rest pend acc)
    (html-text-only x 0 nil nil acc)
    (declare (ignore rest))
    (html-flush-quote pend acc)))

(defun xml-to-html (x)
  ;; Convert the XDOC markup string X to an HTML string.  Returns (mv err
  ;; html), where ERR is the parse error, if any.
  (b* (((mv err tokens) (parse-xml x))
       ((when err)
        (mv err "")))
    (mv nil (str::printtree->str (xml-tokens-to-html tokens nil)))))
