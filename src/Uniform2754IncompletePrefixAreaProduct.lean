import Uniform2754IncompletePrefixWeightedEnvelope
import Uniform2754IncompletePrefixColumnProduct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem
variable {h : ℕ}

theorem areaProduct (D : Ledger q) (M : ℕ → ℚ≥0) (p : ℚ≥0) (hp : 0 < p)
    (stored : ∀ m ≤ q, D.moment m ≤ M m) (d : ↥(Layout.catalog j k L q))
    (v : Tilt q (j.val+1) h L) (R : Roots) (r : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    D.moment (Layout.plan d).pattern.degree * (x^r * v.bill R (flat d) r) ≤
      (v.scale : ℚ) * ((premium M q 0 p : ℚ) * (p:ℚ)^(plain d).old.length) *
        (Extra.base (p:ℚ) (v.marked R r x) (slotsHere L h) *
          Extra.bumps (p:ℚ) (v.marked R r x) (flat d) (slotsHere L h) (plain d).old) := by
  have degree : (plain d).old.length = (Layout.plan d).pattern.degree :=
    (nameLength (plain d).marks).symm
  rw [←degree]
  refine v.weightedEnvelope R r hx (by positivity) (by positivity)
    (D.momentNN _) (flatNN d) (plain d).old (flat d) ?_
  intro s _
  have lim := paidRoll D M p hp stored d s 0 (Nat.zero_le _)
  rwa [pow_zero,one_mul] at lim

#print axioms areaProduct
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
