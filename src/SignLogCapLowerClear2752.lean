import SignLogCapLowerBank2752
import SignLogHeadSites2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Append (pointer Bank)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {s t : MachineState} {p q : Word}

def shifted (p : Word) (i : Fin 128) :=
  p + (BitVec.ofNat 64 i.val <<< (2 : Nat))

theorem shifted_injective (p : Word) : Function.Injective (shifted p) := by
  intro i j eq
  unfold shifted at eq
  have same := congrArg BitVec.toNat (add_left_cancel eq)
  simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq] at same
  apply Fin.ext
  omega

theorem half (i : Fin 128) (valid : Valid p)
    (zero : s.getMem (slot p (i.val/2)) = 0) :
    accessValid (shifted p i) 4 = true ∧ pointer s (shifted p i) = 0 := by
  have ok := valid (i.val/2) (by omega)
  simp only [accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have num : (shifted p i).toNat = (slot p (i.val/2)).toNat + 4*(i.val%2) := by
    unfold MEMORY_BYTES at ok
    simp only [shifted,slot,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
      Nat.shiftLeft_eq] at ok ⊢
    omega
  have base : alignToDword (shifted p i) = slot p (i.val/2) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,num]
    omega
  constructor
  · apply accessValid_of_nat <;> rw [num] <;> omega
  · rw [pointer,WordMem.getWord32_eq,base,zero]
    have h := WordMem.byteOffset_lt_8 (shifted p i)
    rcases show byteOffset (shifted p i) / 4 = 0 ∨ byteOffset (shifted p i) / 4 = 1
        by omega with e|e <;> rw [e] <;> rfl

theorem emptyBank (live : Word → Prop) (valid : Valid p)
    (zero : ∀ j, j < 64 → s.getMem (slot p j) = 0) :
    Bank s (shifted p) live (fun _ => []) (shifted p) :=
  Bank.clear (fun i => (half i valid (zero _ (by omega))).1)
    (fun i => (half i valid (zero _ (by omega))).2) (shifted_injective p)

theorem clearBoth (pc : s.pc = 0x3be8) (layout : Layout s p q) :
    ∃ t, Steps SignerLog.image s 390 390 t ∧ Cleared p q 64 s t ∧
      RegsPreserved changed s t ∧ t.getReg .x26 = 0 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Bank t (shifted p) (fun _ => False) (fun _ => []) (shifted p) ∧
      Bank t (shifted q) (fun _ => False) (fun _ => []) (shifted q) := by
  obtain ⟨t,run,out,regs,z,back,_⟩ := clear clearSite pc layout
  exact ⟨t,run,out,regs,z,back,
    emptyBank _ layout.leftValid (fun j hj => out.zero j hj _ (.inl rfl)),
    emptyBank _ layout.rightValid (fun j hj => out.zero j hj _ (.inr rfl))⟩

#print axioms shifted_injective
#print axioms half
#print axioms emptyBank
#print axioms clearBoth
end Alias29.U2752.LogHeads
