# Validation of the two Interior transport suppliers

| ID | Stage | Owner | Evidence | μG | Raw Lean B | Seconds |
|---|---|---|---|---:|---:|---:|
| W17.ID | 3 | astra-w17 | InteriorDictionary2752 at 889cd2dd9 | 0 | −230017 | 0 |

This tests the existing proposal, with no timing or additional layout
credit. Run the included script on the original supplier sources at
cee444f0abf4f09f2509f38dac20fcf8d441ef0a with a fresh output directory.
The proposal uses only the existing Lean witness literals, packed in
order of first occurrence. No external tables are needed. The report
has SHA-256 c040373eb2a10f50f082e4d57cacb2d24fbde4f060bd0d7e6f4f9cba0bf87fe5.

| Supplier | Rows | Statements retained | Kernel decisions | Lean source SHA-256 |
|---|---:|---:|---:|---|
| N | 513 | 18 | 17 | 654015d498603d968b9f3ba2a9533254821d4f8277a01b74d12bfc5fae17d453 |
| G | 1537 | 28 | 27 | 449f508389bfed90c5d1bc48742dc7db308926258b5d649ba9cea838f5d5c94c |

I independently decoded the resulting Lean literals as binary strings
in increasing bit order. Slicing the identifier at position wi with
width w and then each component at b(nr+j) with width b recovers every
list in the original definitions. The six lag lemmas are used twice.
The only new theorem is expand_length, proved by the two list lengths
as in the paper. The reports cover all 47 theorems. Kernel results are
pending queue validation.
