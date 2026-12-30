import Alias29Reloc
import SignLogCode2752

/-! See docs/reduction/SignLogHeadInstall2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

inductive Quiet (im : Image) (cut : MachineState → Prop) :
    MachineState → MachineState → ℕ → Prop where
  | refl {s : MachineState} : Quiet im cut s s 0
  | step {s u t : MachineState} {n : Nat} {i : Instruction} : ¬ cut s → fetch im s = some i → ordinaryStep s i = some u →
      Quiet im cut u t n → Quiet im cut s t (n+1)

def pad (p : Word) := (p.toNat - 0x1000) / 4

def slice (p : Word) (xs : List (BitVec 32)) : Image :=
  ⟨List.replicate (pad p) 0 ++ xs,[]⟩

variable {p : Word} {xs : List (BitVec 32)} {im : Image} {s t : MachineState}
    {i : Instruction} {n c : Nat} {cut : MachineState → Prop}

theorem slice_at (lo : 0x1000 ≤ p.toNat) (align : p.toNat % 4 = 0)
    (hi : p.toNat + 4 * xs.length < 2^64) : CodeAt (slice p xs) p xs := by
  refine ⟨lo,align,hi,?_⟩
  change xs <+: (List.replicate (pad p) (0 : BitVec 32) ++ xs).drop (pad p)
  simp

theorem slice_fetch (atCode : CodeAt im p xs) (op : fetch (slice p xs) s = some i) :
    fetch im s = some i ∧ p.toNat ≤ s.pc.toNat ∧ s.pc.toNat < p.toNat + 4 * xs.length := by
  obtain ⟨lo,align,_,ys,tail⟩ := atCode
  unfold fetch at op ⊢
  split at op
  next good =>
    rw [if_pos good]
    let j := (s.pc.toNat - 0x1000) / 4
    cases w : (slice p xs).code[j]? with
    | none => rw [show (slice p xs).code[(s.pc.toNat - 0x1000) / 4]? = none from w] at op; cases op
    | some a =>
      have dec : decodeInstruction a = some i := by
        rw [show (slice p xs).code[(s.pc.toNat - 0x1000) / 4]? = some a from w] at op
        exact op
      change (List.replicate (pad p) (0 : BitVec 32) ++ xs)[j]? = some a at w
      have lower : pad p ≤ j := by
        by_contra! lt
        rw [List.getElem?_append_left (by simpa using lt),List.getElem?_replicate,
          if_pos lt] at w
        have : a = 0 := (Option.some.inj w).symm
        subst a
        exact absurd dec (by change none = some i → False; simp)
      rw [List.getElem?_append_right (by simpa using lower),List.length_replicate] at w
      have upper : j - pad p < xs.length := by
        by_contra! bad
        rw [List.getElem?_eq_none bad] at w
        cases w
      have agree : im.code[j]? = some a := by
        have e : (im.code.drop (pad p))[j-pad p]? = some a := by
          rw [show im.code.drop (pad p) = xs ++ ys from tail.symm,
            List.getElem?_append_left upper,w]
        rw [List.getElem?_drop,Nat.add_sub_of_le lower] at e
        exact e
      rw [show im.code[(s.pc.toNat - 0x1000) / 4]? = some a from agree]
      refine ⟨dec,?_⟩
      unfold pad at lower upper
      unfold j at lower upper
      omega
  next => cases op

theorem slice_run (atCode : CodeAt im p xs)
    (clear : ∀ u : MachineState, p.toNat ≤ u.pc.toNat → u.pc.toNat < p.toNat + 4 * xs.length → ¬ cut u)
    (run : Steps (slice p xs) s n c t) :
    Steps im s n c t ∧ Quiet im cut s t n := by
  induction run with
  | refl => exact ⟨.refl _,.refl⟩
  | step op step _ ih =>
    obtain ⟨same,a,b⟩ := slice_fetch atCode op
    exact ⟨.step same step ih.1,.step (clear _ a b) same step ih.2⟩

end Alias29.U2752.SignerLog.Scan.PathWindow
