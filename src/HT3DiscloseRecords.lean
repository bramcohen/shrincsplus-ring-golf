import HT3DiscloseBank
import SignPackFields
import SignPackValidBounds

/-! The 22 output records are the machine packer's inputs 112 to 133. -/

namespace Alias29.U2752.Signer.HT3Disclose
open RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base (nat_lor_eq_add_of_shift)
open Alias29.Images.FieldTree (Node nodeLo0 nodeLo1 nodeHiBit NodeAt)
open Scan
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

open PackValue (addr triple inputs)

variable {s t : MachineState} {xs : List Node} {i : Nat}

/-- No extra bits appear when 129-bit marks are written as three SDs. -/
theorem joined (x : Node) :
    ((record x).third ++ ((record x).second ++ (record x).first)).toNat = x.toNat := by
  have hi : nodeHiBit x = x.toNat / 2^128 := by
    have := x.isLt
    rw [nodeHiBit, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    split <;> omega
  have top := x.isLt
  rw [BitVec.toNat_append, Nat.or_comm,
    nat_lor_eq_add_of_shift ((record x).second ++ (record x).first).isLt,
    BitVec.toNat_append, Nat.or_comm, nat_lor_eq_add_of_shift (record x).first.isLt]
  simp only [record, nodeLo0, nodeLo1, hi, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  omega

structure Records (s : MachineState) (xs : List Node) : Prop where
  size : xs.length = 22
  written : ∀ i < 22, Reveal.Written s (0x70a80+24*i) (record (xs.getD i 0))
  bound : ∀ i < 22, (xs.getD i 0).toNat < 131 * 2^121

theorem Records.node (a : Records s xs) (hi : i < 22) :
    NodeAt s (addr (112+i)) (xs.getD i 0) := by
  have eq : addr (112+i) = Reveal.atN (0x70a80+24*i) := by
    rw [addr, Reveal.atN, show 0x70000 + 24*(112+i) = 0x70a80+24*i by omega]
  rw [NodeAt, eq, show 8#64 = Reveal.atN 8 from rfl,
    show 16#64 = Reveal.atN 16 from rfl, Reveal.plus, Reveal.plus]
  exact a.written i hi

theorem Records.triple_eq (a : Records s xs) (hi : i < 22) :
    (triple s.mem (112+i)).toNat = (xs.getD i 0).toNat := by
  obtain ⟨lo,mid,top⟩ := a.node hi
  unfold MachineState.getMem at lo mid top
  rw [triple, show (16 : Word) = 16#64 from rfl, show (8 : Word) = 8#64 from rfl, top, mid, lo]
  exact joined _

theorem Records.input (a : Records s xs) (hi : i < 22) :
    (inputs s.mem).getD (112+i) 0 = (xs.getD i 0).toNat := by
  rw [PackValue.inputs_get _ (by omega), a.triple_eq hi]

private theorem limits : ∀ i : Fin 22,
    2^(PackCommon.site (112+i.val)).width * (PackCommon.site (112+i.val)).radix =
      131 * 2^121 := by decide +kernel

/-- The last field has low width 120 and radix 262. All 22 have
the same capacity under each of the four wire profiles. -/
theorem Records.valid (a : Records s xs) (k : Fin 4) (hi : i < 22) :
    (triple s.mem (112+i)).toNat <
      2^((Wire.layout k).getD (112+i) (0,0)).1 * ((Wire.layout k).getD (112+i) (0,0)).2 := by
  rw [a.triple_eq hi, PackValid.commonLayout k ⟨112+i,by omega⟩]
  exact (a.bound i hi).trans_eq (limits ⟨i,hi⟩).symm

theorem Records.keep (a : Records s xs)
    (same : ∀ p : Word, 0x70a80 ≤ p.toNat → p.toNat < 0x70c90 → t.getMem p = s.getMem p) :
    Records t xs := by
  refine ⟨a.size, ?_, a.bound⟩
  intro i hi
  rw [Reveal.Written, same, same, same]
  · exact a.written i hi
  all_goals rw [Reveal.atN_nat (by omega)]; omega

#print axioms joined
#print axioms Records.input
#print axioms Records.valid
#print axioms Records.keep
end Alias29.U2752.Signer.HT3Disclose
