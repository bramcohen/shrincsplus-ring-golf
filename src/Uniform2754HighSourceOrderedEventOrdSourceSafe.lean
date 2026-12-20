import Uniform2754HighSourceOrderedEventOrdSourceFlags

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows

theorem flag_clear (x : Nat) (h : (x &&& 2^53) = 0) (hu : x < 2^54) : x < 2^53 := by
  have he := congrArg (fun z => z / 2^53) h
  change (x &&& 2^53)/2^53 = 0 at he
  rw [Nat.and_div_two_pow,Nat.div_self (by decide : 0 < 2^53),Nat.and_one_is_mod] at he
  omega

theorem field_two (x y k : Nat)
    (h : ∀ j ≤ k, field x 98 j + field y 98 j < 2^98) :
    field (x+y) 98 k = field x 98 k + field y 98 k := by
  let f := fun i : Nat => if i = 0 then x else y
  have he : ∀ j ≤ k, acc (fun i => field (f i) 98 j) 2 < 2^98 := by
    intro j hj
    simpa [acc,f] using h j hj
  simpa [acc,f] using acc_field f 2 k he

theorem safe_bound {x y : Nat} (h : safe x y = true)
    (hx : ∀ i < 13, field x 98 i ≤ 2^52) (k : Nat) (hk : k < 13) :
    field x 98 k + field (y &&& payload) 98 k < 2^53 := by
  have he := congrArg (fun n => field n 98 k) (beq_iff_eq.mp h)
  rw [field_and,flag_fields ⟨k,hk⟩,field_two] at he
  · apply flag_clear
    · simpa only [field,Nat.shiftRight_eq_div_pow,Nat.zero_div,Nat.zero_mod] using he
    have := hx k hk
    have := bounded_payload y k hk
    omega
  intro j hj
  have hlt : j < 13 := by omega
  have := hx j hlt
  have := bounded_payload y j hlt
  omega

#print axioms safe_bound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
