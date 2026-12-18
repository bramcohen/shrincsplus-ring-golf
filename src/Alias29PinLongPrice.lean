import Alias29PinLongSegment
import Alias29ContactsTail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
variable {X : Type} {p : X → Path} {S T : Finset X} {M : ℚ} {r : Run} {w : Path}
theorem longPrice (h : r.valid8) (d : r ≠ .dark)
    (old : Sparse p blank S (36+r.first8) M) (sub : T ⊆ S)
    (models : ∀ x ∈ T, Models8 (p x) w r) :
    (T.card:ℚ) ≤ M/2^(r.finalBit8-r.first8) := by
  obtain ⟨_,l,u⟩ := Run.span8 h d
  have k := tailCount old sub (fun x => read (p x) (36+r.finalBit8) (8-r.finalBit8)) univ
    (fun _ _ => mem_univ _) (by
      intro x hx y hy e
      refine ⟨rfl,?_⟩
      funext i
      simp only [read]
      by_cases b : r.first8+i.val < r.finalBit8
      · rw [Nat.add_assoc,prescribed8 (models x hx) (by omega) b,
          prescribed8 (models y hy) (by omega) b]
      have q := congrFun e (⟨r.first8+i.val-r.finalBit8,by omega⟩ : Fin (8-r.finalBit8))
      simp only [read,show 36+r.finalBit8+(r.first8+i.val-r.finalBit8)=36+r.first8+i.val by omega] at q
      exact q)
  rw [card_univ,bitCount,Nat.cast_pow,Nat.cast_ofNat,
    show 44-(36+r.first8)=8-r.finalBit8+(r.finalBit8-r.first8) by omega,pow_add,
    mul_left_comm] at k
  rw [le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_left k (by positivity)
#print axioms longPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
