import Uniform2754HighSourceOrderedEventOrdSourceGrid

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

def lanes := (2^(98*13)-1)/(2^49+1)

def stripe (x b : Nat) := (x >>> (49*b)) &&& lanes

theorem lanes_eq : ∀ i : Fin 13, field lanes 98 i.val = 2^49-1 := by
  decide +kernel

theorem stripe_eq (x b i : Nat) (hi : i < 13) :
    field (stripe x b) 98 i = field x 49 (2*i+b) := by
  have h := lanes_eq ⟨i,hi⟩
  change field lanes 98 i = _ at h
  unfold field at h
  unfold stripe field
  rw [Nat.shiftRight_and_distrib,Nat.and_mod_two_pow,h,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2^49 ∣ (2:Nat)^98),Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,←Nat.pow_add]
  rw [show 49*b+98*i = 49*(2*i+b) by omega]

#print axioms stripe_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
