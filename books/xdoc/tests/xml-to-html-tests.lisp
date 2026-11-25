; XDOC Documentation System for ACL2
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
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
; Author: Grant Jurgensen <grant@kestrel.edu>

(in-package "XDOC")
(include-book "../xml-to-html")

(defmacro test (str expect)
  ;; Check that the XDOC markup STR converts to the HTML EXPECT.
  `(make-event
    (b* (((mv err result) (xml-to-html ',str))
         (- (cw "~s0 --> ~s1~%" ',str result))
         ((when (and (not err)
                     (equal result ',expect)))
          (value '(value-triple :success))))
      (er hard? 'test "Test failed, expected ~s0" ',expect)
      (value '(value-triple :fail)))))

(defmacro test-text (str expect)
  ;; Check that the text of the XDOC markup STR, without tags, is EXPECT.
  `(make-event
    (b* (((mv err tokens) (parse-xml ',str))
         (result (str::printtree->str (xml-tokens-to-html-text tokens nil)))
         (- (cw "~s0 --> ~s1~%" ',str result))
         ((when (and (not err)
                     (equal result ',expect)))
          (value '(value-triple :success))))
      (er hard? 'test-text "Test failed, expected ~s0" ',expect)
      (value '(value-triple :fail)))))

(defmacro test-error (str)
  ;; Check that the XDOC markup STR is rejected.
  `(make-event
    (b* (((mv err result) (xml-to-html ',str))
         ((when (and err
                     (equal result "")))
          (value '(value-triple :success))))
      (er hard? 'test-error "Test failed, expected an error for ~s0" ',str)
      (value '(value-triple :fail)))))


; Tags that map to fixed HTML

(test "<p>Some <b>bold</b>, <i>italic</i> and <u>underlined</u> text.</p>"
      "<p>Some <b>bold</b>, <i>italic</i> and <u>underlined</u> text.</p>")

(test "<code>(f x)</code>"
      "<pre class=\"code\">(f x)</pre>")

(test "<tt>a</tt> <v>b</v> <sf>c</sf>"
      "<span class=\"tt\">a</span> <span class=\"v\">b</span> <span class=\"sf\">c</span>")

(test "<box><p>x</p></box>"
      "<div class=\"box\"><p>x</p></div>")

(test "<table><tr><th>a</th><td>b</td></tr></table>"
      "<table class=\"xtable\"><tr><th>a</th><td>b</td></tr></table>")

(test "a<br/>b"
      "a<br/>b")

(test "<h3 id=\"x\">Title</h3>"
      "<h3>Title</h3>")


; Tags that are not handled are dropped, keeping their contents

(test "<foo>a <b>b</b></foo>"
      "a <b>b</b>")


; Typographic quotes

(test "``double'' and `single'"
      "&#8220;double&#8221; and &#8216;single&#8217;")

(test "don't"
      "don&#8217;t")

(test "'''"
      "&#8221;&#8217;")

(test "'<b>x</b>'"
      "&#8217;<b>x</b>&#8217;")

(test "'&apos;"
      "&#8221;")

(test "`<foo></foo>`"
      "&#8220;")

(test "<tt>``a''</tt> <v>don't</v>"
      "<span class=\"tt\">``a''</span> <span class=\"v\">don't</span>")

(test "<code><b>'x</b> &apos;y</code>"
      "<pre class=\"code\"><b>'x</b> 'y</pre>")


; Entities

(test "a &amp; b &lt; c &gt; d &quot;e&quot;"
      "a &amp; b &lt; c &gt; d &quot;e&quot;")

(test "x &mdash; y &rarr; z"
      "x &#8212; y &#8594; z")


; Links

(test "<see topic=\"ACL2____APPEND\">append</see>"
      "<a href=\"ACL2/APPEND.html\">append</a>")

(test "<see topic=\"C_42____A____B\">link</see>"
      "<a href=\"C_42/A____B.html\">link</a>")

(test "<a href=\"https://example.com/?a=1&amp;b=2\">An <b>example</b></a>"
      "<a href=\"https://example.com/?a=1&amp;b=2\" target=\"_blank\"><span class=\"nobr\">An example<img src=\"Icon_External_Link.png\" title=\"External link to https://example.com/?a=1&amp;b=2\"/></span></a>")

(test "<srclink>foo</srclink>"
      "<a class=\"srclink\" title=\"Find-Tag in Emacs\" data-srclink=\"foo\">foo</a>")


; Images and colors

(test "<img src=\"res/pic.png\"/>"
      "<div class=\"ximg\"><img src=\"./res/pic.png\"/></div>")

(test "<icon src=\"res/icon.png\"/>"
      "<img src=\"./res/icon.png\"/>")

(test "<color rgb=\"#ff0000\">red</color>"
      "<span style=\"color: #ff0000\">red</span>")


; Math

(test "<math>x' <b>y</b> &lt; z</math>"
      "<div class=\"mathblock\">x' y &lt; z</div>")

(test "<mathfrag>a_1</mathfrag>"
      "<span class=\"mathfrag\">a_1</span>")


; Symbolic test vectors

(test "<stv><stv_labels><stv_name></stv_name><stv_label>t0</stv_label></stv_labels><stv_inputs>dropped<stv_line><stv_name>a</stv_name><stv_entry>1</stv_entry></stv_line><b>dropped</b></stv_inputs><stv_outputs><stv_line><stv_name>b</stv_name><stv_entry>_</stv_entry></stv_line></stv_outputs></stv>"
      "<table class=\"stv\" cellspacing=\"0\" cellpadding=\"2\"><tr class=\"stv_labels\"><th class=\"stv_name\"></th><th class=\"stv_label\">t0</th></tr><tr class=\"stv_input_line\"><th class=\"stv_name\">a</th><td class=\"stv_entry\">1</td></tr><tr class=\"stv_output_line\"><th class=\"stv_name\">b</th><td class=\"stv_entry\">_</td></tr></table>")

(test "<stv_line>x</stv_line>"
      "x")


; Text without tags

(test-text "<p>The <see topic=\"ACL2____APPEND\">append</see> function's ``result'' &amp; <tt>more</tt></p>"
           "The append function&#8217;s &#8220;result&#8221; &amp; more")


; Markup that does not parse

(test-error "<p>unclosed")

(test-error "<b>mismatched</i>")
