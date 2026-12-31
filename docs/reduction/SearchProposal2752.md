# Reconstruct the three V search tables

Use the RoleComparison snapshot. Uniform2754V4 through V6 contain
namespaces U4 through U6 and the 12 level checks used by the search
proof. The snapshot has an import spelling mismatch. It pairs files
called V with U imports and uses Alias29SearchCost where the inventory
contains Alias29SearchRows. Keep U namespaces and use the module
spellings of the integrating tree. Validate consumers after mapping.

## Owner rows

Let S = 2^64, W = 2^32, z = 18446798701602677395 and up(x,y) =
floor(xy/S)+1. Use the same symmetric input A on both sides. At
point i = 2,...,2C let j = floor(i/2), p = j(i−j), and
g = up(up(x,A[i−j]),A[j]). Initially x = up(z,z) and update x
to up(x,z) after each emitted point. Induction on j gives precisely
the two successive pts cases, stopping at the last even point.

For zero-width joins replace z by pwU z 4 8, computed by processing
the four bits 1,0,0,0 from the leading end. Start at S, square with
up at each bit and multiply by z with up at each one. For T positive
the allPairs bound is W before the first point with p ≥ T and zero
thereafter. Hence the run pays W times g at the first such point,
or W times the last g when exhausted. After division apply prefix
maximum with initial S as in fill. Use a constant S list up to index
5, then caps (25,616), (17,274), (15,211) respectively. These are the
three ownerRow results. Retain the exact owners4, owners5 and owners6
decisions of Uniform2754Search.

## Other rows

Thin starting at i = 2 and advance by 1+floor(i/48) after each
selected point. This is the equality branch of thin with D = 48.
Start at T = 1, previous = S. Put c = 2^b and X = (T−1)c.
Advance T by max(1,floor(T/200)). For b = 4 retain the first 80
proposals from the old decoder and set M = 2026. For b = 8,9 use
no seeds and M = 0. The latter levels have empty prow, so run0
is run1. The retained 80 entries cover all nonempty run0 exceptions.

Drop thin keys through X+floor(X/8)+16c+M. Set pc to the next thin
key, or S on exhaustion. Take all full points X < p < pc then all
remaining thin points. These thresholds are increasing, so dropping
from the original lists has the same effect as dropping incrementally.
At small T, skipped p ≤ X have bound W and therefore charge zero.
The keys are below S in every level.

Keep a residual q starting at W and accumulated cost r starting at zero.
At each point let v = p(c−1) and u = floor(vW/(v+(p−X)^2))+1.
Set q' = min(q,u), add g(q−q') to r and replace q by q'. This
one-step identity gives the run recurrence by induction. Finish by
adding q times the last full g. Take the maximum of the previous cell
and the ceiling of this result divided by W. This is the least natural
passing both tests in cells at that position. Feed the expansion full
200 of the computed row to the next level.

## Interface

Use eval% with the following signatures. Keep every statement and
proof of lev3 etc., root and fee byte for byte. In particular retain

```lean
-- Uniform2754.U4
theorem lev3 : lev 18446798701602677395 8 616 owners owners v3 = true ∧
    1183 < (full 200 v3).length := by decide +kernel
```

The proposal functions have types
`owners (half cap : Nat) : List Nat` and
`level (b C n : Nat) (A seed : List Nat) : List Nat`. Recompute the
tables as proposals only. No new theorem about the generator is needed
for validity. The existing checks are the trust boundary. All 1,104
owner cells and 8,030 level cells match independently, including 240
retained seeds. No μG change. Trial remains conditional on overlay
availability, consumer checks and execution cost.

The integrated inputs at e5218de4e already resolve the import spellings.
Run `python3 -I -B generators/SearchProposal2752.py` with an optional
fresh output directory. The three generated files in basename order
(basename, NUL, source, NUL) have SHA256
`4dbb07c2eb10c2ecaefa10ca0d731820560e4fa85878092850b6bf5482343c06`.
They use 7,943 raw bytes plus the 2,022-byte helper against 108,329
raw previously. Replace only 74,170 planned bytes for a conditional
saving of 64,205. The helper is propositional-proof free. The twelve
level checks and six root and fee checks remain unchanged.
