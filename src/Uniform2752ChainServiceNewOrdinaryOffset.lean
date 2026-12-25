import Uniform2752ChainServiceNewOrdinary
import Uniform2753ServiceOffsetCharge
set_option autoImplicit false

/-! 2,752 port of `Uniform2754ChainServiceNewOrdinaryOffset`: statement-identical (`linearOff` is generic in `z`, `zn`, tables, offsets `k`); only namespace and imports change. `Uniform2753ServiceOffsetCharge` (amine-next only) has no numerals of the 2,753 signature. NOT compiled.
API assumed from the other agent's ports (read from their drafts, not compiled): `Uniform2752.Trees.Shape`
(`leaf n`, `join m C n a b` = modulus, child width, output width); `Uniform2752.Salt.{Levels, Last, step, G, Tape}`
(`Uniform2752SaltQuote`); `Uniform2752.Reuse.{fits, Line, Row, rowsOK, expand, Charge, sheet, Mon}` with the scale `S`
as an EXPLICIT first argument (`fits S m C k d`, `rowsOK S ls m d extra n p y rs`, `Charge S ls m d extra T y`)
(`Uniform2752ReusePrefixFee`, `Uniform2752ReuseLines`); `Uniform2752.Reuse.Ordinary.{prefixBound, discrete}`
(`Uniform2752ReuseGeo`).  Names the originals take from `Uniform2754ChainServiceNewGeo`/`Price` that those drafts do not
export (`ordinate`, `Tb`, `approved`, `grid`, `envelope`, `chargeBound`, `finalBill`, `Line.majorant`) are still assumed
under the same names (risk R4). -/
/-! `Ordinary.linear` with offsets. The statement is `linear` with `chargeBound` replaced by
`chargeBoundOff`. Hypotheses added to `linear`: an offset function `k`; `low : LowOff m k ls`
(every line is non-negative at the two zero-cost indices); `over`, the offset overhead inequality
for every target `T` (in place of `fit : fits m C k d = true`); and the line test is `approvedOff`. -/
namespace Uniform2752.Service.Fee.Ordinary
open Uniform2752.Trees Uniform2752.Salt Uniform2752.Reuse Uniform2752.Reuse.Ordinary Alias29.SearchCost ShrincsGolfCandidate.Match Finset BigOperators
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500

theorem linearOff {z : ℝ} {zn wt C n m d b : ℕ} {l r : Uniform2752.Trees.Shape}
    {A B : List ℕ} {ls : List Line} {rs : List Row} (k : ℕ → ℕ)
    (hz : 1 ≤ z) (hn : z * S ≤ zn)
    (a : Table z wt l A) (c : Table z wt r B)
    (hc : 0 < C) (ha : C < A.length) (hb : C < B.length) (hm : 0 < m)
    (low : LowOff m k ls)
    (over : ∀ T, 0 < T → ((T - 1 + b : ℕ) : ℝ) + workloadOff C m b k ≤ T + (d : ℝ) / S)
    (app : approvedOff m k (grid Nat.mul zn C A B) ls = true)
    (rows : rowsOK S ls m d 0 n 0 S rs = true) :
    Table z wt (.join m C n l r) (S :: expand 0 rs) := by
  obtain ⟨mon, h⟩ := sheet rows
  refine ⟨⟨mon, rfl⟩, .join a.2 c.2 ?_⟩
  intro j hj
  letI : NeZero m := ⟨hm.ne'⟩
  rw [stepEq]
  rcases Nat.eq_zero_or_pos j with e | ht
  · subst j
    have zero (u : Tape C (Fin m)) : reach u 0 = 0 := by
      apply Nat.eq_zero_of_not_pos
      unfold reach
      rw [lt_tauH]
      simp
    simp [zero, cost, ordinate, a.1.2, c.1.2, S_pos.ne']
  exact chargeBoundOff k hz hn hc ha hb hm ht low (over j ht) app (h j ht hj)

#print axioms linearOff
end
end Uniform2752.Service.Fee.Ordinary
