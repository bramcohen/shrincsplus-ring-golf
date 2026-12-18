import Alias29PinFlexInterval
import Alias29PinFlexFar
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

variable [DecidableEq X] {i j t : ℕ} {M N : ℚ} {A B U V : Finset X} {y : Site}
theorem sumSite (sub : V ⊆ A ∪ B) (ha : Sparse p blank A t M) (hb : Sparse p blank B t N) :
    Sparse p blank V t (M+N) := by
  intro T st eq
  have a := ha (T ∩ A) inter_subset_right
    (fun x hx z hz => eq x (mem_inter.mp hx).1 z (mem_inter.mp hz).1)
  have b := hb (T ∩ B) inter_subset_right
    (fun x hx z hz => eq x (mem_inter.mp hx).1 z (mem_inter.mp hz).1)
  have u : T ⊆ T ∩ A ∪ T ∩ B := by
    intro x hx
    rcases mem_union.mp (sub (st hx)) with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,h⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hx,h⟩)
  have k := Nat.cast_le (α:=ℚ) |>.mpr ((card_le_card u).trans (card_union_le _ _))
  rw [Nat.cast_add] at k
  refine (mul_le_mul_of_nonneg_right k (by positivity : (0:ℚ) ≤ 2^(44-t))).trans ?_
  rw [add_mul];exact add_le_add a b
def twoFee (j age : ℕ) := if 12 ≤ age then (2:ℚ)^j/2048 else 3*(2:ℚ)^j/2048
theorem paired (e : Club p w A i (j-1) M) (m : Club p w B i j M)
    (l : 2 ≤ j) (age : i+1+10 ≤ t) (stop : t ≤ 44) (av : V ⊆ A ∪ B)
    (dest : ∀ a ∈ V,(p a).site t=y)
    (u : ∀ a ∈ V ∩ A,∃ x,markAt (p a) w i (j-1) x ∧ 0 ≤ x ∧ x < (0:ℤ)+(edgeSpan j:ℤ))
    (v : ∀ a ∈ V ∩ B,∃ x,markAt (p a) w i j x ∧ 1 ≤ x ∧ x < (1:ℤ)+(innerSpan j:ℤ)) :
    Sparse p blank V t (M*twoFee j (t-(i+1))) := by
  have r := m.width
  have pos : 0 < innerSpan j := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j-1)
    unfold innerSpan;omega
  have a := e.interval inter_subset_right 0 (Nat.succ_pos _ : 0 < edgeSpan j)
    u (by omega) stop (fun x hx => dest x (mem_inter.mp hx).1)
  have b := m.interval inter_subset_right 1 pos v (by omega) stop (fun x hx => dest x (mem_inter.mp hx).1)
  have k : V ⊆ V ∩ A ∪ V ∩ B := by rw [←inter_union_distrib_left];exact subset_inter (Subset.refl _) av
  refine sparseMono p (sumSite k a b) (Subset.refl _) ?_
  rw [show t-(i+1+(j-1))=t-(i+1)-j+1 by omega,
      show t-(i+1+j)=t-(i+1)-j by omega,mul_div_assoc,mul_div_assoc,←mul_add]
  apply mul_le_mul_of_nonneg_left _ e.low
  unfold twoFee
  split
  · exact farFee l r (by omega) (by omega)
  exact nearFee l r (by omega)
#print axioms paired

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
