import Uniform2754CompleteTargetAverage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Density
variable {s n : ℕ}

/-- The prefix restrictions ignore all directions strictly beyond the cut. -/
def TailClosed (h : s ≤ 46) (S : Finset Seed) : Prop :=
  ∀ x ∈ S, ∀ v : Fin (46-s) → Bool, restore ((key s x).1,v) (history h x) ∈ S

theorem tailCopies (h : s ≤ 46) {S : Finset Seed} (closed : TailClosed h S)
    (v : Fin (46-s) → Bool) :
    (S.filter fun x => (key s x).2 = v).card * 2^(46-s) ≤ S.card := by
  let B := (S.filter fun x => (key s x).2 = v) ×ˢ (univ : Finset (Fin (46-s) → Bool))
  let f := fun p : Seed × (Fin (46-s) → Bool) =>
    restore ((key s p.1).1,p.2) (history h p.1)
  have mem : ∀ p ∈ B, f p ∈ S := fun p hp =>
    closed p.1 (mem_filter.mp (mem_product.mp hp).1).1 p.2
  have inj : Set.InjOn f ↑B := by
    intro p hp q hq eq
    have k := congrArg (key s) eq
    have hist := congrArg (history h) eq
    simp only [f,keyRestore] at k
    simp only [f,historyRestore] at hist
    have same : key s p.1 = key s q.1 :=
      Prod.ext (Prod.mk.inj k).1 ((mem_filter.mp (mem_product.mp hp).1).2.trans
        (mem_filter.mp (mem_product.mp hq).1).2.symm)
    refine Prod.ext ?_ (Prod.mk.inj k).2
    exact (restoreKey h p.1).symm.trans (by rw [same,hist,restoreKey])
  simpa [B,Fintype.card_fun] using card_le_card_of_injOn f mem inj

/-- The normalized base fee absorbs the mean over target positions. -/
theorem meanOfClosed (h : s ≤ 46) {S : Finset Seed} (closed : TailClosed h S)
    {L : ℕ} (lo : 0 < L) (hi : L ≤ 2049) :
    meanBound s S ((S.card : ℚ) / 2^46 / L) := by
  intro v
  let N := (S.filter fun x => (key s x).2 = v).card
  have copies : (N : ℚ) * 2^(46-s) ≤ S.card := by exact_mod_cast tailCopies h closed v
  have num : (L : ℚ) ≤ 2049 := by exact_mod_cast hi
  calc
    (N : ℚ) ≤ ((S.card : ℚ) / 2^(46-s)) := (le_div_iff₀ (by positivity)).mpr copies
    _ = (L : ℚ) * ((S.card : ℚ) / 2^46 / L * 2^s) := by
      rw [show (2 : ℚ)^46 = 2^(46-s)*2^s by rw [← pow_add,Nat.sub_add_cancel h]]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right num (by positivity)

#print axioms meanOfClosed
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
