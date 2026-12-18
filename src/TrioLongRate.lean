import TrioLongMark
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio.Joint (wire)
open scoped Classical
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 9000
variable {q : ℕ} (k l : ℕ)
def indicatorOf (g : Gaps) (j : LongMark l) (v : Path) : ℕ :=
    if longMark g l (wire v) = j then 1 else 0
abbrev repeated (g : Gaps) (j : LongMark l) (B : Fin q → Path) :=
    k ≤ (Rare.hits (indicatorOf l g j) 1 B).card
abbrev relay (B : Fin q → Path) :=
    ∃ g : Gaps, markValid g l ∧ ∃ j : LongMark l, repeated k l g j B

theorem indicatorCap (g : Gaps) (hg : markValid g l) (j : LongMark l) :
    umean Path (fun v => if indicatorOf l g j v = 1 then 1 else 0) ≤ 1/2^(33+l) := by
  apply le_trans _ (longAtom g l hg j)
  apply umean_mono
  intro v
  unfold indicatorOf
  split <;> norm_num

def relayRate (q : ℕ) : ℚ := 15^3 * ((2049^3*2^l) * (q.choose k * (1/2^(33+l):ℚ)^k))
theorem relayProbability :
    umean (Fin q → Path) (fun B => if relay k l B then 1 else 0) ≤ relayRate k l q := by
  have one (g : Gaps) :
      umean (Fin q → Path) (fun B => if markValid g l ∧ ∃ j : LongMark l, repeated k l g j B then 1 else 0) ≤
      Fintype.card (LongMark l) * (q.choose k * (1/2^(33+l):ℚ)^k) := by
    by_cases hg : markValid g l
    · simp only [hg,true_and]
      exact someEvent (fun j B => k ≤ (Rare.hits (indicatorOf l g j) 1 B).card) _ fun j =>
        tailFixed _ (indicatorOf l g j) 1 k (indicatorCap l g hg j)
    simp only [hg,false_and,if_false,umean_const]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
  apply (someEvent (fun g B => markValid g l ∧ ∃ j : LongMark l, repeated k l g j B) _ one).trans
  simp only [relayRate,Gaps,LongMark,Triple,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (by ring)
#print axioms relayProbability
end
end Short2755.Primary.TrioCross
