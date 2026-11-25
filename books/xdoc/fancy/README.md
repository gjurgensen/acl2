# ACL2 XDOC Fancy Viewer

`xdoc::save` writes a manual as a static website: a directory of files that
any web server can serve, and that a browser can also show straight from
disk.  This directory, `xdoc/fancy`, holds the files that are copied into
every manual as they are.  The pages themselves are written by
`xdoc/save-fancy.lisp`, which converts each topic's markup to HTML with
`xdoc/xml-to-html.lisp`.


## What a Manual Contains

| File | Contents |
| --- | --- |
| `PKG/NAME.html` | One page per topic, in a directory per package: the page of the topic with key `ACL2____APPEND` is `ACL2/APPEND.html`. |
| `index.html` | The top topic's page.  Its script also sends old links of the form `index.html?topic=KEY` to the topic's page. |
| `letter-A.html` ... `letter-Z.html` | All topics, alphabetically. |
| `search.html` | The search page; see [Search](#search). |
| `xnav.js`, `xshort.js` | Each topic's key, name and subtopics, for the navigation tree and the jump-to box, and each topic's `:short`, for descriptions shown on hover. |
| `pagefind/` | The search index. |
| `download/` | Archives of the whole manual, including the search index, if `xdoc::save` is called with `:zip-p t`. |
| `res/` | Images from resource directories (see `xdoc::add-resource-directory`). |

It also contains the files of this directory, including:

| File | Contents |
| --- | --- |
| `xdoc.js` | The script used by all pages. |
| `xdoc.css` | The stylesheet used by all pages. |
| `search.js` | The script of the search page. |
| `lib/fonts/` | The fonts, from Google Fonts, under the SIL Open Font License (see the `OFL-*.txt` files there). |
| `lib/katex/` | KaTeX, which renders the math in topics. |

The links in all pages are relative to the manual's directory, which a topic
page names as its base (`<base href="../">`).

The pages work without JavaScript.  The script adds expanding and collapsing
in the navigation tree, descriptions on hover, the jump-to box, math
rendering, Emacs source links, the mobile menu button, and a button showing
all subtopics in full.

`xnav.js` and `xshort.js` are loaded with script elements because browsers do
not let pages opened from disk fetch other files.  For the same reason, the
button showing all subtopics in full, which fetches their pages, appears only
when the manual is served over HTTP(S).


## Search

The search page ranks topics by one score with two parts: how well the
topic's text matches the query, as scored by [Pagefind](https://pagefind.app),
a search library for static sites; plus a bonus if the topic's name is the
query, or a smaller one if it starts with the query.  An exact name match thus
always comes first; `search.js` has the details.  The index in `pagefind/` is
made by running the `pagefind` program over the manual's directory, which
`xdoc::save` does when `pagefind` is installed; the topic pages mark their
content for indexing with `data-pagefind-body`.  The search page needs
Pagefind 1.x from 1.5 on, and was tested with 1.6.0; `xdoc::save` warns about
other versions.

Pagefind fetches its index files, so full-text search works only when the
manual is served over HTTP(S).  Opened from disk, the search page matches
topic names only, and explains how to serve the manual.


## Viewing a Manual on Your Computer

Open `index.html` in a browser.  Everything works except full-text search.
For that too, serve the directory, for instance by running

```
python3 -m http.server --bind 127.0.0.1
```

in the manual's directory and opening <http://localhost:8000/>.


## Deploying a Manual

Copy the manual's directory to a web server.  No server-side code or database
is needed, so the files can also be served from a content delivery network or
object storage.

Links in the forms used by earlier versions of the manual go to the topic
pages: `index.html?topic=KEY`, `index.html?search=TEXT`,
`index-seo.php?xkey=KEY` and `HTML/KEY.html`.  On Apache, the `.htaccess` file
in this directory sends them there with permanent redirects, if the server
allows `.htaccess` files to use `mod_rewrite` (`AllowOverride FileInfo`).  On
other servers, set up the equivalent redirects.  Without any, the script in
`index.html` still sends `index.html?topic=KEY` to the topic's page.


## Developing

To work on the files here, save a small manual, e.g., XDOC's own
documentation, from an ACL2 session in `books/xdoc`:

```lisp
(include-book "all")
(xdoc::save "./temp-manual" :redef-okp t)
```

Then copy edited files from `xdoc/fancy` into `temp-manual` and reload the
page in the browser.  Changes to the layout of the pages are made in
`save-fancy.lisp`, and need the manual to be saved again.
