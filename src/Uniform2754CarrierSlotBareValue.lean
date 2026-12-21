import Uniform2754CarrierSlotBare
import Uniform2754CarrierSlotMachine

/-! Compare the integer evaluator with the packed menu definitions. -/
namespace Uniform2754.CarrierSlot.Bare
noncomputable section
set_option maxHeartbeats 2200000

def Input.rule (u : Input) := Machine.rule u.q u.s u.d u.policy
def Input.times (u : Input) := Machine.ticks (u.s+u.d)

theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    cases k with
    | zero => simp [binom]
    | succ k => rw [binom,ih,ih,Nat.choose_succ_succ]

theorem fac_eq (n : ℕ) : fac n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fac,ih,Nat.factorial_succ]

theorem add_eq (f : ℕ → ℕ) (n : ℕ) : add f n = sumTo f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [add,ih,sumTo]

theorem tariff_eq (u : Input) (k : ℕ) :
    tariff (u.s+u.d) k = ((u.times k).plain,(u.times k).used) := by
  unfold Input.times Machine.ticks tariff
  split <;> rfl

theorem value_eq (B : ℕ) (u : Input) (k m : ℕ) :
    value B u k m = CarrierSlot.value B (u.rule.rate k) (u.times k) m := by
  rw [value,add_eq,CarrierSlot.value]
  apply congrArg (fun f => sumTo f (m+1))
  funext y
  simp only [term,binom_eq,tariff_eq,ticks,partPos,pos,Part.marks,Part.early,splitPart]
  rfl

theorem packet_eq (B : ℕ) (u : Input) (b l g : ℕ) :
    packet B u b l g = packetValue B u.rule u.times b l g := by
  induction l generalizing g with
  | zero => rfl
  | succ l ih =>
    rw [packet,packetValue]
    split
    · rfl
    simp only [add_eq,value_eq,ih]
    rfl

#print axioms packet_eq
end
end Uniform2754.CarrierSlot.Bare
