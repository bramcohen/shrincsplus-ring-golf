# Lower requests from completed reveals

The entry for HT1 is 0x1e00. The entry for HT0 is 0x1f64. From
each entry four ordinary instructions clear the pad, load the tree
index from 4320, shift it by 19 or 9 and call the tree. The cursor
at 0x1908 is separate from the pad at 0x18f8.

`LogCap.reveal_request` needs the saved caller data, the correct
cursor and a support predicate excluding the pad. It preserves every
other memory word. `LogCap.from_reveal` instantiates the support with
`extra` and composes the four steps with `LogCap.report` conditional
on the search run. This leaves 3,082,488 ordinary cycles of the row
allowance for the remaining transfers. The caller supplies the
saved data and cursor from the preceding reveal.

Run `scripts/SignLogHeadRequest2752.py` to check both installed calls.
