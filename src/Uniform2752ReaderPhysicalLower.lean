import Uniform2752ReaderPhysicalHeader
import Uniform2752CoupledDisj

/-! ReaderPlacementDesign2752 §2. All rings at a widened valid
position belong to the owner block, even with an invalid unary
operand or nonce. Also include the root and upper wire channels. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
open ShrincsGolf Uniform2754.Calls
open Short2755.Primary.RootGame.FitsCert
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 600

def ownerBlock (p : P) (q : Query) : Prop :=
  q.1 = 0 ∧ ((∃ r : Wire.Ring, r.p = Wire.widen (packed p) ∧ r.packet = q.2.toNat) ∨
    (∃ r : Wire.Root, r.p = Wire.widen (packed p) ∧ r.packet = q.2.toNat) ∨
    (∃ c x y, Wire.upper (packed p) c x y = q.2.toNat))

theorem ring_block (p : P) (r : Wire.Ring) (h : r.p = Wire.widen (packed p)) :
    ownerBlock p (ringQuery r) := by
  refine ⟨rfl, Or.inl ⟨r,h,?_⟩⟩
  simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound]

def ownerTag (w : ℕ) : Prop :=
  (w % 256 = 231 ∧ w / 2^90 % 64 ≤ 1) ∨
    w % 4096 = 1280 ∨ w % 4096 = 1536 ∨ w % 4096 = 4

theorem owner_tag {p : P} {q : Query} (hq : ownerBlock p q) : ownerTag q.2.toNat := by
  rcases hq.2 with ⟨r,_,e⟩ | ⟨r,_,e⟩ | ⟨c,x,y,e⟩
  · rw [← e]
    exact .inl ⟨ring_low r, (ring_row r).trans_le (by omega)⟩
  · rw [← e]
    right; left
    unfold Wire.Root.packet
    omega
  · rw [← e]
    right; right
    cases c <;> simp only [Wire.upper, Wire.header] <;> omega

theorem owner_shape {q : Query} (h : ownerTag q.2.toNat) : Shape q := by
  unfold ownerTag at h
  unfold Shape
  right
  omega

theorem owner_low {w : ℕ} (h : ownerTag w) : w % 256 = 0 ∨ w % 256 = 4 ∨ w % 256 = 231 := by
  unfold ownerTag at h
  omega

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
