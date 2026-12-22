import Uniform2754CompleteCenterGate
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
open Coins.Account Paired Wide.Repair.Hybrid
open PhysicalRanks
variable {n s B : ℕ} {c : Fin n → Account} {g : Fin n → List Act}
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected

/-- Compare a target cylinder of fixed tail against all 2049 displacements.
No representative is needed for a displacement with empty fiber. -/
theorem centerSum (hs : s ≤ 36) (hB : B ≤ s) (prog : ∀ i, program s (c i) (g i))
    (T K A M C : Finset (Fin n)) (sub : T ⊆ A) (centers : C ⊆ A)
    (idle : ∀ i, i ∉ A → ∀ a ∈ g i, a = .idle)
    (v : DrawRanks n) (u : Bonus n) (t : Tape) (U : Finset Tape)
    (tail : ∀ r ∈ U, ∀ i : Fin (46-s), r ⟨i.val,by omega⟩ = t ⟨i.val,by omega⟩)
    (q : ℕ) (copies : ∀ y, (U.filter fun r => displacement s B r t = y).card ≤ q)
    (S : Fin n → Finset Seed) (level : Fin n → ℕ) (d : Fin n → ℚ) (dn : ∀ i, 0 ≤ d i)
    (mean : ∀ i ∈ A, meanBound s (S i) (d i))
    (peak : ∀ i ∈ A, bounded s (S i) (d i * surcharge M level i)) :
    (∑ r ∈ U, ∑ x ∈ Fintype.piFinset S, gate s B g T K C v r u x) ≤
      (q : ℚ) * (2049 * ((∏ i ∈ A, d i) * markedFactor M A level) *
        ∑ z ∈ Fintype.piFinset (expand S A), gate s B g T K C v t u z) := by
  let G := gate s B g T K C v t u
  let F := fun y (x : Fin n → Seed) => G (rebase s y ∘ x)
  have nn : ∀ z, 0 ≤ G z := by
    intro z
    unfold G gate test Masks.ind
    split_ifs <;> norm_num
  have agree (y : Site) (x z : Fin n → Seed) (e : keys s x = shifted A y (keys s z)) :
      F y x = G z := by
    unfold F G gate
    rw [shiftCenter s B A C centers t y x z e,
      shiftedTest hs hB prog T K A sub idle v u t y x z e]
  have bound := markedEnlarge (by omega : s ≤ 46) S A M level d dn mean peak F G nn
    agree
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))
  rw [← sum_fiberwise_of_maps_to (fun r (_ : r ∈ U) => mem_univ (displacement s B r t)),mul_sum]
  refine sum_le_sum fun y _ => ?_
  let V := U.filter fun r => displacement s B r t = y
  refine le_trans (b := ∑ _r ∈ V, ∑ x ∈ Fintype.piFinset S, F y x) ?_ ?_
  · apply le_of_eq
    refine sum_congr rfl fun r hr => sum_congr rfl fun x _ => ?_
    obtain ⟨mem,eq⟩ := mem_filter.mp hr
    unfold F G gate
    rw [rebaseCenter s B C r t x,rebaseTest hs hB prog T K A sub idle v u r t x (tail r mem),eq]
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (copies y)) (sum_nonneg fun x _ => nn _)

theorem centerRenew (hs : s ≤ 36) (hB : B ≤ s) (prog : ∀ i, program s (c i) (g i))
    (T K A M C : Finset (Fin n)) (sub : T ⊆ A) (centers : C ⊆ A)
    (idle : ∀ i, i ∉ A → ∀ a ∈ g i, a = .idle)
    (v : DrawRanks n) (t : Tape) (U : Finset Tape)
    (tail : ∀ r ∈ U, ∀ i : Fin (46-s), r ⟨i.val,by omega⟩ = t ⟨i.val,by omega⟩)
    (q : ℕ) (copies : ∀ y, (U.filter fun r => displacement s B r t = y).card ≤ q)
    (S : Fin n → Finset Seed) (level : Fin n → ℕ) (d : Fin n → ℚ) (dn : ∀ i, 0 ≤ d i)
    (mean : ∀ i ∈ A, meanBound s (S i) (d i))
    (peak : ∀ i ∈ A, bounded s (S i) (d i * surcharge M level i)) :
    (∑ r ∈ U, renewCount B (Account.restrict (goal B r) s (centerSlice s B C r S) g) T K v r) ≤
      (q : ℚ) * (2049 * ((∏ i ∈ A, d i) * markedFactor M A level) *
        renewCount B (Account.restrict (goal B t) s (centerSlice s B C t (expand S A)) g) T K v t) := by
  simp_rw [gateEq]
  rw [← Return.avgMultiple,← Return.avgMultiple]
  let F := fun r u => ∑ x ∈ Fintype.piFinset S, gate s B g T K C v r u x
  have swap : (∑ r ∈ U, avg (F r)) = avg (fun u => ∑ r ∈ U, F r u) := by
    unfold avg
    rw [← sum_div,sum_comm]
  rw [swap]
  exact avgMono fun u => centerSum hs hB prog T K A M C sub centers idle v u t U tail q copies S
    level d dn mean peak

#print axioms centerRenew
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
