# Direct pooled rates without a packed geometric series per point

W21.60 replaces the arithmetic inside the 290 paired checks of
LateDirectPool1 through LateDirectPool5. It includes the two-flag
traversal of W22.T5 at 5a25dd03a. W17.GM at 256fe6efd
already describes the signed recurrence and finishes by Horner
evaluation. W21.60 is an exclusive alternative to T5 plus GM.
The extra step here checks field bounds to avoid even the final
Horner packing and the subsequent outer divisions. Use the same
accumulator invariant for either implementation. The +24000 B
and −1000 s below replace both rows together. Do not add these
figures to either row.
Use the definitions of LateDirectBankSums and LateDirectBank at
b8ee8499f. Keep both rate tables, all flags, the original budget,
rounding, read positions and LateDirectBankSumsEq.test_eq.

## A signed list invariant

Fix f, d ≤ 28 and i. Set u = width f, b = block f, L = 28−d,
R = budget u b d L i + 1 and T = R^29. In the namespace
Uniform2754.LateProduct.Fast.Bank.Sums propose the following
pure arithmetic interface. The packing function appears only
in the proof.

~~~lean
def pack (T : Nat) : List Int → Int
  | [] => 0
  | a :: xs => a + T * pack T xs

def bump (C : Nat) : Int → List Int → List Int
  | _, [] => []
  | h, a :: xs => (a+h) :: bump C (h*C) xs

theorem pack_bump (T C L : Nat) (h : Int) (xs : List Int)
    (len : xs.length = L+1) :
    pack T (bump C h xs) =
      pack T xs + h * (geom (T*C) L : Int)

theorem read_pack (R : Nat) (xs : List Int) (k s : Nat)
    (hr : 0 < R) (hk : k < xs.length)
    (ok : ∀ x ∈ xs, 0 ≤ x ∧ x < (R^29 : Nat)) :
    read 28 k s R (pack (R^29) xs).toNat =
      (xs[k]'hk).toNat / R^s % R

theorem moment_sound (table : Table) (f d : Nat) (i : Bool)
    (hd : d ≤ 28) (ok : momentTest table f d i = true) :
    (test table f d i false && test table f d i true) = true
~~~

For geom prove g(0) = 1 and g(l+1) = 1 + x g(l) at fixed
ratio x. For x = 0 or 1 unfold the special cases. For x ≥ 2,
induction gives (x−1) times the proposed sequence equal to
x^(l+1)−1. Exact division by the positive x−1 proves agreement.
The bump lemma follows by induction on L generalizing h and xs.
At zero there is one cell. At a successor, the tail contributes
T times h C times the previous geometric sum. Add the h in the
head and use the recurrence. Length is preserved. If h = 0
return xs unchanged. If C = 0 only the first cell changes.
Avoid forming the unused final product on a singleton.

Start two lists A and B of L+1 signed zeros. Traverse points b once.
At (c,x,y,z,w) take

    h = c * fastTariff u b d R i false x y z w
    C = PairLite.center b R x y z w.

If w ≤ FastRows.cap b update B by bump C (−h), otherwise
update A by bump C h. Compute C only for nonzero h. The old
tariff at true is the negative of the false tariff inside and
zero outside. Indeed only the leading axis in fastTariff changes,
from −1 to 1 inside and from 1 to 0 outside. expand is linear
in that factor, including the early zero exit.

Consequently pack T A minus pack T B equals the old signed wrap
for false, and pack T B equals the old signed wrap for true.
Induct over the list using pack_bump and distributivity, with
initial pack values added on each side. This also proves the
claim if the new fold visits points in reverse order. Form the
two final lists D = zipWith subtraction A B and B. Their lengths
agree, so by induction packing D subtracts the packed values.
Do not truncate either input or any partial sum.

## Eliminate the outer packing from the executable check

For each of D and B check every cell z satisfies 0 ≤ z < T.
This is a checked premise. No positivity assumption on the
individual tariffs is needed. Induction gives nonnegative pack
on every suffix. Thus for a head z with tail ys the natural
packed value is z.toNat + T * (pack T ys).toNat. Division by
T drops exactly that head and remainder by T recovers it.
Induct on k using T^(k+1) = T*T^k and nested division to
obtain read_pack. When R = 1 the checks force all cells to zero
and the same argument works.

Define momentTest to perform this single fold and the following
checks. For output o at cell k, start with z.toNat. For each s
from zero through k+d inclusive, compare the remainder modulo R
to Bank.read table (pool f k d i o) s and advance by division
by R. Induction gives quotient z.toNat / R^s before that step.
Use read_pack with the signed wrap identity to recover exactly
Sums.rate. Induction on the comparison count gives Bank.check,
and induction on 29−d gives every for test. This proves
moment_sound for the two flags. Use its conclusion for each old
paired sum theorem. Keep sums1 through sums5 and poolCertified.
The only large power needed in the new comparison is the single
field bound R^29. Force consumption of the pair at one match
before projecting fields, and test for duplicate kernel reduction.

## Arithmetic pilot and price

Run `python3 -I -B docs/reduction/scripts/ReaderMoment2752.py`.
It builds the projected multiplicities from Alias29Alphabet and
the counts by inclusive sums on digits shifted by one. It computes
the original ceiling at the full tuple, decodes the 62 header and
447 body blocks of LateDirectTables.poolTable, and checks the
moment bounds, every stored upper bound and zero final quotients
at the actual R. A second test at R = 17 and T = 31 compares both
signed pack identities to direct geometric evaluation on all
290 inputs. This second test does not require digit separation.

| f | points | old nonzero tariff terms with C,L positive across flags | same after flag sharing | recurrence products | rate comparisons |
|---|---|---|---|---|---|
| 1 | 1187 | 37100 | 21364 | 309778 | 34220 |
| 2 | 1187 | 37100 | 21364 | 309778 | 34220 |
| 3 | 1187 | 37100 | 21364 | 309778 | 34220 |
| 4 | 2338 | 146988 | 84348 | 1182434 | 34220 |
| 5 | 1974 | 125550 | 71928 | 1008324 | 34220 |

All 171100 rate comparisons passed, with both field bounds at all
8700 cells. These are Python results. The 383838 geometric terms
are semantic occurrences. Kernel sharing could reduce actual work.

Reserve 24000 B total including the W22.T5 traversal. In the
6000 CPU second Late direct allocation of W22.TR1 at da60e4f09,
suppose the displaced arithmetic costs 20 percent. At 50 μs
per recurrence product and list update, 3120092 products cost
156.005 seconds rounded up. Allow another 43.995 seconds for
all other changes. This gives a conditional 1000 CPU seconds
saved, break-even at 1/30 of that allocation, and a loss of
200 seconds if there is no displaced cost. No additional credit
for the signed flag traversal, the cheaper rate reads or launches.
Do not multiply the historic elapsed times by a CPU conversion.
Pilot family 4 with replay and memory measurement. Reject if
list reduction or retained intermediate terms make the change
slower. The security charge is zero.
