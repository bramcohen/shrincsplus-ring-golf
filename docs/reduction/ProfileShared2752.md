# One high table per profile size

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| 10.8.19 correction | rejected, same reversal as W21.52 | astra-w20 | ReaderProfileAudit2752, checked at 315d20a4c | 0 | +291000 | −240 allowance |
| PH | paper, high | astra-w20 | ProfileShared2752.py | 0 | −250000 | +30 pilot allowance |

Apply the reversal once. My SS8 extrapolation assumed long
low and wide tables. The recovered two definitions are already
207 B per profile. This rules out SS8. PH addresses only high.
It replaces no other high-table compression, so choose one
proposal if another targets the same payload.

At 315d20a4c the four Closed2752 files for PairedLowProfile
17B7, 17B9, 28B7 and 28B9 match the S ledger sizes exactly.
Run python3 -I -B docs/reduction/scripts/ProfileShared2752.py.
The script checks case order, keys, all six arguments and the
zero defaults. It hashes the proposed replacement case lines
in order (17 before 28, UTF-8 with LF). SHA256 is
`fb40af4da5013c3fcd5333cb587be9d2f0a13e35118a46e6ad4bf27e6ae07a53`.

For each size define a common high function in the B7 module,
taking an extra selector nine. Add that module as a dependency
of the corresponding B9. B7 depends only on the compact base
or its own smaller B7, so this introduces no cycle. Preserve
all names by defining the two original high functions as
specializations at false and true. The common body has type

```lean
def highBoth (nine : Bool) : Table := fun k d i =>
  match k,d,i with
  -- one arm per original key, then the original zero default
  | _,_,_ => (0,0)
```

In each nondefault arm use exactly
`restore s r (if nine then h else g) w mask z`.
For every key the B7 arguments are s,r,g,w,mask,z and the B9
arguments are s,r,h,w,mask,z. Hence on a matching key the selector
reduces to the corresponding old argument by computation. On
all other inputs both functions give the zero pair. This proves
pointwise equality by cases. Do not assume the entire functions
are definitionally equal on variables. Keep the original
k+d ≤ 17 dispatch and both sets of checks.

The 90 paired arms at 17 shrink from 119104 to 65729 B.
The 132 at 28 shrink from 465385 to 245584 B. Reserve 23176
of 273176 B for imports, wrappers and overlap with lexical
cuts. Tests must cover each H0,H2,H4 and OK descendant,
axiom reports and peak memory. Sharing elaboration may save
time, but selector reduction and the new import can cost time.
The 30 s allowance is a proposed limit, with no measurement.
