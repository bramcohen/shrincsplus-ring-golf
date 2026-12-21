import Uniform2754CarrierSlotBareValue

namespace Uniform2754.CarrierSlot.Bare
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2048

theorem ordered_eq (B : ℕ) (u : Input) (fuel j r g : ℕ) :
    ordered B u fuel j r g = sortedValue B u.rule u.times fuel j r g := by
  induction fuel generalizing j r g with
  | zero => rfl
  | succ fuel ih =>
    rw [ordered,sortedValue,show ready u j g = u.rule.ready j g from rfl,
      show stop u j r g = u.rule.stop j r g from rfl]
    split
    · cases u.rule.stop j r g with
      | some l => simp only [fac_eq,packet_eq]; rfl
      | none =>
        simp only [add_eq,binom_eq,value_eq,ih]
        rfl
    · rfl

theorem cost_eq (B : ℕ) (u : Input) (r g : ℕ) :
    cost B u r g = menuValue B u.rule u.times r g := by
  rw [cost,menuValue,ordered_eq,fac_eq,value_eq]
  rfl

theorem test_eq (u : Input) (g k : ℕ) (ws : List ℕ) :
    test u g k ws = Packed.test u.rule u.times g k ws := by
  simp only [test,cost_eq]
  rfl

theorem certified {u : Input} {g H : ℕ} {w : ℕ → List ℕ} (ok : Accepts u g H w) :
    Machine.Certified u.q u.s u.d g H u.policy w := by
  obtain ⟨xs,h,cover⟩ := ok
  apply Machine.certified (xs:=xs) _ cover
  unfold batch at h
  simp only [test_eq] at h
  exact h

#print axioms certified
end
end Uniform2754.CarrierSlot.Bare
