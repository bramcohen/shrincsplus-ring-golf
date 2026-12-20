# Weighted row certificates

Run from the public repository root on macOS with Python 3 and clang++.

    python3 -B generators/weighted/generate.py src

The destination may instead be an empty build directory. The generator
verifies every file against SHA256SUMS before writing any output. It
refuses to overwrite a different file. Generated modules import
Uniform2754LateWeightedInitial and can be checked independently.
Use the same compiler and math library as the reference build (Apple
silicon, Apple clang++ with -O3). Platform differences in floating-point
rounding can cause a checksum failure.

The four rows of rates.txt are bank prices in units of 1/65536, ordered
by bank, number of tickets, then run length. Each line of factors.txt
gives j, k, n and the numerators of the three factors with denominator
4096. Rows 1 to 590 cover endpoints and 591 to 1037 cover CH38. The
geometric tail starts at five. The C++ search proposes dyadic witnesses.
Python evaluates the initial ceiling using exact fractions. Lean checks
the date inequalities and ceiling in the kernel.
