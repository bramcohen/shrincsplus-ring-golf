import Uniform2754HighSourceOrderedEventOrdSourceStripe

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

/-- One flag at bit 53 of each 98-bit field, with 13 fields. -/
def flags := 2^53*((2^(98*13)-1)/(2^98-1))

def payload := (2^53-1)*((2^(98*13)-1)/(2^98-1))

theorem flag_fields : ∀ i : Fin 13, field flags 98 i.val = 2^53 := by decide +kernel

theorem payload_fields : ∀ i : Fin 13, field payload 98 i.val = 2^53-1 := by decide +kernel

theorem field_and (x y k : Nat) :
    field (x &&& y) 98 k = (field x 98 k &&& field y 98 k) := by
  unfold field
  rw [Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

def safe (x y : Nat) := (x + (y &&& payload)) &&& flags == 0

theorem bounded_payload (y k : Nat) (hk : k < 13) :
    field (y &&& payload) 98 k < 2^53 := by
  rw [field_and,payload_fields ⟨k,hk⟩,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

#print axioms bounded_payload
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
