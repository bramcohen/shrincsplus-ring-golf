import Alias29PinEndMark
import Alias29PinTFresh
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paired PhysicalRanks
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
variable {X : Type} {p : X → Path} {S T : Finset X} {M : ℚ} {w : Path}
    {u : ℕ} {key : X → Fin u} {g : Status}
def tBill (x y : Site) := (∑ b : Column, ∑ a : Column, terminalCharge x y a b : ℕ)
theorem payFresh (hw : (w.site 0).val < u)
    (old : Paired.History p key w S 9 M g) (sub : T ⊆ S)
    (ne : ∀ x ∈ T, (p x).site 44 ≠ w.site 44) :
    (∑ x ∈ T, (tBill ((p x).site 44) (w.site 44):ℚ)) ≤
      M * startPin u 9 44 g * (12*34070) := by
  let f := fun x => (p x).site 44
  let F := univ.erase (w.site 44)
  have h : ∀ x ∈ T, f x ∈ F := fun x hx => mem_erase.mpr ⟨ne x hx,mem_univ _⟩
  have k (y : Site) : ((T.filter fun x => f x=y).card:ℚ) ≤ M * startPin u 9 44 g :=
    sparseCount (initialPin hw old ((filter_subset _ _).trans sub)
      (readyLate old (t:=44) (by decide)) le_rfl (y:=y) (fun _ hx => (mem_filter.mp hx).2))
  have nn : 0 ≤ M * startPin u 9 44 g := (Nat.cast_nonneg _).trans (k (w.site 44))
  rw [←sum_fiberwise_of_maps_to h]
  refine le_trans (b:=M * startPin u 9 44 g * ∑ y ∈ F, (tBill y (w.site 44):ℚ)) ?_ ?_
  · rw [mul_sum]
    apply sum_le_sum
    intro y _
    have l : (∑ x ∈ T.filter (fun x => f x=y), (tBill ((p x).site 44) (w.site 44):ℚ)) =
        ∑ _x ∈ T.filter (fun x => f x=y), (tBill y (w.site 44):ℚ) := by
      apply sum_congr rfl
      intro x hx
      rw [show (p x).site 44=y from (mem_filter.mp hx).2]
    rw [l,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (k y) (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ nn
  rw [←Nat.cast_sum]
  exact_mod_cast freshRate (w.site 44)
#print axioms payFresh
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
