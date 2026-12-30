import Uniform2754ChainRadiusProofJointShiftLight

/-! SourceUniformStart2752.md. -/
namespace RetainPacked2752.Fresh
set_option autoImplicit false
set_option maxHeartbeats 1000000
open AgeWords

def directAge (q bits unit extra : Nat) (X : Nat → Nat → Nat) : Nat → Nat
  | 0 => X 0 0
  | n+1 =>
    let F := directAge q bits unit extra X n
    let a := slot q bits unit unit 1
    slot q bits extra extra F + a^n *
      (slot q bits unit unit (X (n+1) 0) + slot q bits (2*unit) unit (X (n+1) 1))

theorem directAge_eq (q bits unit extra V d : Nat) (X : Nat → Nat → Nat)
    (h : ∀ z ≤ d, ∀ t ≤ 1, X z t = sample V z t) :
    directAge q bits unit extra X d = foldAge q bits unit extra V d := by
  induction d with
  | zero => exact h 0 (by decide) 0 (by decide)
  | succ n ih =>
    rw [directAge,foldAge,ih (fun z hz => h z (by omega)),
      h _ (Nat.le_refl _) 0 (by decide),h _ (Nat.le_refl _) 1 (by decide)]

theorem slot_scale (q bits a b C x : Nat) :
    slot q bits a b (C*x) = C * slot q bits a b x := by
  simp only [slot,Nat.shiftLeft_eq,Nat.mul_add,Nat.mul_assoc]

def basis (q bits unit extra : Nat) : Nat → Nat
  | 0 => 1
  | n+1 =>
    let a := slot q bits unit unit 1
    slot q bits extra extra (basis q bits unit extra n) +
      a^n * (a + slot q bits (2*unit) unit 1)

theorem basis_eq (q bits unit extra C n : Nat) :
    directAge q bits unit extra (fun _ _ => C) n = C * basis q bits unit extra n := by
  have e (a b : Nat) : slot q bits a b C = C * slot q bits a b 1 := by
    simpa only [Nat.mul_one] using slot_scale q bits a b C 1
  induction n with
  | zero => rw [directAge,basis,Nat.mul_one]
  | succ n ih =>
    rw [directAge,basis,ih,slot_scale,e unit unit,e (2*unit) unit,
      ← Nat.mul_add, Nat.mul_left_comm _ C, Nat.mul_add C]

#print axioms directAge
#print axioms directAge_eq
#print axioms slot_scale
#print axioms basis
#print axioms basis_eq
end RetainPacked2752.Fresh
