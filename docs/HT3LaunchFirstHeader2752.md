# The first pair header

`HT3LaunchFirstHeader2752` proves `Loaded.first_table_header` for both
2,752-byte images under the same fixed HASH. Starting at `Loaded`, the
descent takes 24 steps and the tip save takes 62 steps. The empty twin
scan and return to frame 256 take another 4 and 25 steps. This reaches
the pair handler in 115 steps, 262 cycles and one compression.

The END write at frame 513 and cursor write at frame 256 leave
`addr 256 + 32` unchanged. Reading that word back from the installed heap
gives `0x3200`. The theorem also supplies the pair and empty-table
preconditions. `Loaded.first_table_frame` also preserves all memory
outside the packet, the right record and those two frame writes. The
[caller workspace proof](HT3Workspace2752.md) uses this stronger result.

`Loaded.first_header` packages this result with `k = 10` in the form of
`FirstHeader` from `Uniform2754StatusCleanFirst`. In that module, given
`r : Loaded m h seed ra sp s`, the intended applications are
`third_clean r r.first_header` and `r.fifth_clean_header r.first_header`.
The standalone proof imports only `HT3LaunchLazyJoin2752`.
