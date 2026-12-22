# Late product rate pilot

Run in an empty scratch directory. Set `g` to the absolute path of this directory.
Use a C++17 compiler with GMP and GMPXX on the include and library paths.

```sh
c++ -std=c++17 -O3 "$g/rategen.cpp" -lgmpxx -lgmp -o rategen
c++ -std=c++17 -O3 "$g/bundle.cpp" -lgmpxx -lgmp -o bundle
python3 -B "$g/rateinput.py" 28 64 >terms.txt
./rategen <terms.txt >bank.txt
./bundle 2 0 <bank.txt >bundle.txt
python3 -B "$g/trans.py"
```

The input alphabet is read from src/Alias29Alphabet.lean. The pilot uses
degree 28 and width 64. The bundle arguments select block class (0, 1 or 2)
and incoming bit. Class 2 covers blocks 2 through 7. Only class 1 depends
on the width. For class 0 only the centered lane pair is used.

The intermediate bank lines contain b, e, l, incoming flag, outgoing flag,
tag, hexadecimal radix and hexadecimal matrix value. The intermediate
bundle places e inside each descending lane. The transpose puts e outside
the lanes and emits the numeric word lookup Transposed.lookup k d.
Generate each bank in its own directory. This is a proposal generator.
The required certificate for each word is Fast.RateOK from
Uniform2754LateProductRateSpec.

## Finite row checks

From the checkout root run `python3 -B generators/late_product/rows.py`.
The script enumerates degrees 7 through 28, widths 16, 32 and 64, and both
values of c. The generated Uniform2754LateProductRows modules import
Uniform2754LateProductRateWords and the Lean setup and cost definitions.
Their proofs check all k from zero through the degree using kernel reduction.
The aggregate exports Fast.allRows. The proof of rate adequacy is separate.

## Fixed matrix identity

Run `python3 -B generators/late_product/identity.py` from the checkout root.
The script enumerates the five non-top branches and the single top case
of Fast.cache, using the ranges in the script. It generates one Lean module
per early degree, a top check and their aggregate. Each test compares the
two outgoing flags and all permitted late degrees directly with the literals
in Uniform2754LateProductRateCacheData. Uniform2754LateProductRateSound
connects these checks to the original matrix at radix 2^544.

## Census channels at blocks 8 and 9

Use the same C++17/GMP build of rategen as above. Run from a scratch
directory with `g` set to this generator directory.

```sh
python3 -B "$g/rateinput.py" 10 16 last >last-terms.txt
./rategen <last-terms.txt >last.txt
python3 -B "$g/tail.py" <last.txt
```

Block class 3 selects Alias29Alphabet.last. The 66 splits through degree
ten have fixed 544-bit digits and a stride of 29 digits. Each generated
SatTail module checks the literal values at both outgoing flags by kernel
reduction of the signed formula. SatTailRead proves that only those
retained coefficients are needed.
