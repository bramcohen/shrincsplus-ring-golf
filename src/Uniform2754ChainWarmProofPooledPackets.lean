import Uniform2754ChainRimWarmMasks
import Uniform2754ChainWarmProofJoined
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial





namespace MenuDP
namespace BatchMenu
namespace Join
namespace Grouped

theorem upper {α β : Type} [Fintype α] {eligible : α → Prop} {a : α}
    {key : α → β} {f : α → ℕ} {z : ℕ}
    (h : ∀ i, eligible i → key i = key a → f i ≤ z) : ceilingOn eligible key a f ≤ z := by
  letI : DecidablePred (fun x => eligible x ∧ key x = key a) := fun _ => Classical.propDecidable _
  unfold ceilingOn
  apply Finset.sup_le
  intro i hi
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hi
  exact h i h₁ h₂

/-- The initializer uses one precise profile for small degrees and maxima by size
    at higher degrees. Only valid pairs of owner and mask need an entry. -/
theorem initial {q c n j z : ℕ} {d : Fin 4} {v : Mask} {big : Bool}
    (valid : v ∈ Bands.first d)
    (entry : ∀ i m, m ∈ Bands.first i →
       (if 13 ≤ q ∧ big then m.card = v.card else i = d ∧ m = v) →
       initialRows q i c m big n 0 j ≤ z) :
    frontRow q d c v big n j ≤ z := by
  unfold frontRow
  dsimp only
  split
  next h =>
    apply upper
    intro x hx he
    exact entry x.1 x.2 hx (by rw [if_pos h];exact he)
  next h => exact entry d v valid (by rw [if_neg h];exact ⟨rfl,rfl⟩)

/-- The choice of pooled key depends on the queried fresh count. Select that
    key first. Use only degree-zero fresh coefficients for all eligible rows. -/
theorem final {q h s n j z : ℕ} {v : Mask} {big : Bool}
    (valid : allowed q (h,v))
    (entry : ∀ l m, allowed q (l,m) →
       (if 13 ≤ q ∧ (big ∨ 4 ≤ s) then lastKey (l,m) = lastKey (h,v) else l = h ∧ m = v) →
       finalRows q l m big n 0 j ≤ z) :
    backRow q h v big s n j ≤ (n.choose s * 4^s) * z := by
  have sized : h%12=h := Nat.mod_eq_of_lt (by have t : h ≤ min 11 q := valid.1;omega)
  unfold backRow
  dsimp only
  split
  next cond =>
    apply upper
    intro x hx he
    apply (Fresh.final q x.1.val x.2 big n s j).trans
    apply Nat.mul_le_mul_left
    apply entry _ _ hx
    rw [if_pos cond]
    change lastKey (x.1.val,x.2) = lastKey (h%12,v) at he
    rwa [sized] at he
  next cond =>
    exact (Fresh.final q h v big n s j).trans
      (Nat.mul_le_mul_left _ (entry h v valid (by rw [if_neg cond];exact ⟨rfl,rfl⟩)))

#print axioms initial
#print axioms final
