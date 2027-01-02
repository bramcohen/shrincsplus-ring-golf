import VerifierPathBounds
import VerifierRing2752

/-! The digest determines both short flags. Its route count sets
the owner limit, and the saved position words determine the four
comparisons against the image's tree cutoffs. -/
namespace Alias29.U2752.Verifier.PathBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Accepted Place)
open Alias29.Images.Fields (height)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

def classify (p : Place) : Fin 4 :=
  ⟨(if p.2.1.val < 960 then 0 else 1) + (if p.2.2.2.val < 312 then 0 else 2),
    by split_ifs <;> decide⟩

def profile (a : Accepted) := classify (RingDigits.positions a)

theorem profile_eq (a : Accepted) : (profile a).val = Locate.profileOf a := rfl

def position (p : Place) (l : Fin 4) :=
  [p.1.val,p.2.1.val,p.2.2.1.val,p.2.2.2.val].getD l.val 0

theorem selected (p : Place) (l : Fin 4) :
    (if position p l < cutoff l then 0 else 1) = shallow (classify p) l := by
  rw [(parameters l).1]
  fin_cases l
  · change (if p.1.val < 512 then 0 else 1) = 0
    exact if_pos p.1.isLt
  · change (if p.2.1.val < 960 then 0 else 1) = (classify p).val % 2
    unfold classify
    split_ifs <;> norm_num
  · change (if p.2.2.1.val < 512 then 0 else 1) = 0
    exact if_pos p.2.2.1.isLt
  · change (if p.2.2.2.val < 312 then 0 else 1) = (classify p).val / 2
    unfold classify
    split_ifs <;> norm_num

private theorem owner_count (p : Place) :
    height p.2.1.val p.2.2.2.val = repeats (classify p) 0 + 1 := by
  rw [(heights _).1]
  unfold col row classify height
  split_ifs <;> norm_num

variable {z u s : MachineState} {a : Accepted}

theorem metadata (d : RingDigits.AtUnpack z u a) :
    u.getMem 4392 = BitVec.ofNat 64 (profile a).val ∧
    u.getMem 4376 = BitVec.ofNat 64 (repeats (profile a) 0 + 1) ∧
    ∀ l : Fin 4, (u.getMem (BitVec.ofNat 64 (4328+8*l.val))).toNat =
      position (RingDigits.positions a) l := by
  refine ⟨d.profile, ?_, ?_⟩
  · rw [d.header _ (by decide), profile, ← owner_count]
    rfl
  · intro l
    have low : ∀ j : Fin 4, (BitVec.ofNat 64 (4328+8*j.val)).toNat < 5120 := by decide
    rw [d.header _ (low l)]
    generalize h : RingDigits.positions a = p
    unfold RingDigits.metadata
    rw [h]
    fin_cases l
    · change (BitVec.ofNat 64 p.1.val).toNat = p.1.val
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · change (BitVec.ofNat 64 p.2.1.val).toNat = p.2.1.val
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · change (BitVec.ofNat 64 p.2.2.1.val).toNat = p.2.2.1.val
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · change (BitVec.ofNat 64 p.2.2.2.val).toNat = p.2.2.2.val
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem decrement : ∀ k : Fin 4,
    (BitVec.ofNat 64 (repeats k 0 + 1) - 1).toNat = repeats k 0 := by decide +kernel

/-- Start at PC 7464. The setup loads the saved count and subtracts
one. No numerical depth or final-slot parameter is needed. -/
theorem owner {sig : Wire.Sig2752 (profile a)} (d : RingDigits.AtUnpack z u a)
    (pc : s.pc = 7464) (tab : Parent.Loaded s sig)
    (ptr : s.getReg .x24 = Combine.slot 0x5000 0)
    (level : s.getReg .x28 = 0) (last : s.getReg .x25 = u.getMem 4376 - 1) :
    Segment image (Draw sig 0 s) s (blocks (profile a) 0) (ordinary (profile a) 0) := by
  refine owner_bound ⟨.inl pc, tab, ptr, room _ _, ?_⟩ pc
  rw [level, last, (metadata d).2.1, decrement, show (0 : Word).toNat = 0 by rfl, Nat.zero_add]

end Alias29.U2752.Verifier.PathBudget
