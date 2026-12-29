import SignLogOwnerRows2752

/-! Read the full initial inventory from the new allocation trace.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Heap (Inventory FitsRows Checks Modulus)
open Uniform2752.JoinLabel (divisor)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {s t : MachineState} {h : Height}

theorem fits (h : Height) : FitsRows (caps h) 1 0x104000 h.count := by
  cases h <;> simp only [caps,capacity,List.cons_append,List.nil_append,List.drop_succ_cons,
    List.drop_zero,FitsRows] <;> decide

theorem checks (h : Height) : Checks (rows h) (moduli h) 1 h.count := by
  cases h <;> repeat' refine And.intro (fun lt => ?_) ?_
  all_goals first
    | exact ⟨rfl,by unfold Uniform2752.JoinLabel.Fits; decide,rfl⟩
    | exact False.elim (by revert lt; decide)
    | rw [Checks]; decide

theorem inventory (trace : RowsTrace (rows h) 1 s t) (base : s.getReg .x9 = 0x104000)
    (heap : s.getReg .x13 = 0x101000) (id : s.getReg .x14 = 0) :
    Inventory h t (fun _ => 0) ∧
    (∀ j, 1 ≤ j → j < 2*h.count → t.getMem (framePtr j+24) = 0) ∧
    ports t = ports s := by
  have nodes := trace.nodes (layout h) (by decide) heap (fun _ => id)
  rw [base] at nodes
  have inner (j : Nat) (lo : 1 ≤ j) (hi : j < h.count) : Modulus t j := by
    obtain ⟨m,fit,f⟩ := Heap.installed trace (layout h) (fields h) (checks h)
      (by decide) heap (fun _ => id) lo hi
    refine ⟨m,fit,(congrArg (BitVec.zeroExtend 64) f.modulus).trans ?_⟩
    have := fit.2.1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth_of_le (by decide),
      BitVec.toNat_setWidth,atByte,divisor,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
        (show m < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  exact ⟨⟨fun _ lo hi => (Heap.read (h := h) nodes (fits h) lo hi).1,inner⟩,
    fun _ lo hi => (Heap.read (h := h) nodes (fits h) lo hi).2,
    (trace.installed (layout h) (by decide) heap (fun _ => id)).2.1⟩

#print axioms fits
#print axioms checks
#print axioms inventory
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
