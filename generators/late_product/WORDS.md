# Terminal-independent rate words

The checked lookup uses six banks of rates with 304 fractional bits. The
input is `src/Alias29Alphabet.lean`. Use the generators and WideNat from
`bramcohen/w4-kh` at 633cba94 or a compatible merged revision.

Run the following from the repository root with a C++17 compiler and GMP
on the include and library paths. The scratch directory holds the compiled
generators, intermediate matrix values and 21 generated Lean modules.

```sh
set -eu
g="$PWD/generators/late_product"
w="$(mktemp -d)"
c++ -std=c++17 -O3 "$g/rategen.cpp" -lgmpxx -lgmp -o "$w/rategen"
c++ -std=c++17 -O3 "$g/bundle.cpp" -lgmpxx -lgmp -o "$w/bundle"
for u in 16 32 64; do
    python3 -B "$g/rateinput.py" 28 "$u" > "$w/terms$u"
    "$w/rategen" < "$w/terms$u" > "$w/bank$u"
done
python3 -B "$g/words.py" "$w" "$w/bundle" "$w/generated"
cmp "$w/generated/Uniform2754LateProductRateWords.lean" src/Uniform2754LateProductRateWords.lean
cmp "$w/generated/Uniform2754LateProductRateWords.sha256" tables/Uniform2754LateProductRateWords.sha256
(cd "$w/generated" && shasum -a 256 -c Uniform2754LateProductRateWords.sha256)
```

Compile the generated `Uniform2754LateProductRateData*.lean` files against
`Uniform2754LateProductWideNat` and add their olean directory to the import
path before compiling `Uniform2754LateProductRateWords`. The manifest covers
only the generated data. The lookup and the mathematical proofs live in
the public source tree.

For a fixed pair of degrees k and d the low end of each word starts at
split e = 0. The lanes within each split have descending index, so the low
end stores lane 4(k+d+1)−1. The numerical proposal is the ceiling of the
corresponding combined count times 2^304 divided by `Dot.unit b (k+d)`.

## Fixed radix and row checks

Continue in the same shell. Repack each coefficient in 544 bits. Widths
16 and 32 contribute only the second block. The width-64 bank supplies
the shared top and middle blocks as well.

```sh
c++ -std=c++17 -O3 "$g/repack.cpp" -lgmpxx -lgmp -o "$w/repack"
mkdir "$w/fixed"
for u in 16 32; do
    "$w/repack" --second-only < "$w/bank$u" > "$w/fixed/bank$u"
done
"$w/repack" < "$w/bank64" > "$w/fixed/bank64"
python3 -B "$g/cache.py" "$w/fixed" "$w/generated" > "$w/pairs"
cmp "$w/generated/Uniform2754LateProductRateFixed.sha256" tables/Uniform2754LateProductRateFixed.sha256
(cd "$w/generated" && shasum -a 256 -c Uniform2754LateProductRateFixed.sha256)
```

Each line of `pairs` names a literal module and its dependent check
module. Compile the former with RateProject and WideNat available.
The latter also needs RateWords, RateRange and RateFour. Each row proof
checks four lanes for each survivor count against six fixed-radix slices.
The theorem `grouped_sound` recovers the original per-lane inequalities.
Identifying those coefficients with the defining matrix is a separate
proof obligation.
