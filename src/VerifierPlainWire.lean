import VerifierPlain2752
import VerifierWireFixed2752

/-! Supply the leaf quotient and all the plain chain inputs from the
typed fixed records of a decoded 2,752-byte signature. -/
namespace Alias29.U2752.Verifier.LayerFields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.CountScreen hiding row
open Keygen.RootPackets (Pair)
open PairWrite (Ends)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {s t o : MachineState} {k l : Fin 4} {w : Wire.Sig2752 k}
  {x : BitVec 144} {v : Draw.Entry l.val} {p : Pair}

theorem quotient (f : FixedWire.Fields s w) (l : Fin 4) :
    LayerCheck.quotient s l = (w.leaf l).val ∧
    LayerCheck.quotient s l < LayerCheck.fieldRadix l := by
  have pos : ∀ j : Fin 4, LayerCheck.record j = Combine.slot 0x3160 j.val := by decide
  have radix : ∀ j : Fin 4, LayerCheck.fieldRadix j = 2^(Wire.leafW j) * Wire.leafH j :=
    by decide +kernel
  rw [LayerCheck.quotient, pos, f.sibling, radix]
  exact ⟨rfl,(w.leaf l).isLt⟩

def combined (w : Wire.Sig2752 k) (l : Fin 4) (v : Draw.Entry l.val) :=
  (w.leaf l).val * newCT l.val + v.carry

theorem sibling (f : FixedWire.Fields s w) (l : Fin 4) (v : Draw.Entry l.val) :
    LayerCheck.sibling s l v = combined w l v := by
  rw [LayerCheck.sibling, (quotient f l).1, combined]

private theorem address {first i k : Nat} (lo : 48 ≤ first) (hi : first ≤ 112)
    (width : k ≤ 13) (h : i < k) :
    first - 2 + i < 131 ∧
    8192 + 32*(first - 1 + i) = 8224 + 32*(first - 2 + i) := by omega

/-- The salt is field zero and has no slot. The guard occupies the
first slot, followed by 131 marks. -/
def index (l : Fin 4) (i : Nat) := Plain.first l - 2 + i

theorem mark (f : FixedWire.Fields s w) (l : Fin 4) (i : Nat)
    (hi : i < (layer l.val).plain) :
    ∃ h : index l i < 131, Plain.field s l i = (w.marks ⟨index l i,h⟩).val := by
  have limits : ∀ j : Fin 4, 48 ≤ Plain.first j ∧ Plain.first j ≤ 112 := by decide
  obtain ⟨bound,eq⟩ := address (limits l).1 (limits l).2 (Plain.size l).2 hi
  refine ⟨bound,?_⟩
  have pos : Plain.record l i = Combine.slot 0x2020 (index l i) :=
    congrArg (BitVec.ofNat 64) eq
  rw [Plain.field, pos]
  exact (f.marks ⟨index l i,bound⟩).field

def marks (w : Wire.Sig2752 k) (l : Fin 4) : Ends := fun i =>
  if h : index l i < 131 then BitVec.ofNat 129 (w.marks ⟨index l i,h⟩).val else 0

theorem plain (f : FixedWire.Fields s w) (l : Fin 4) : Plain.Fields s l := by
  intro i hi
  obtain ⟨h,e⟩ := mark f l i hi
  rw [e, Nat.mul_comm 131 (2^121)]
  exact (w.marks ⟨index l i,h⟩).isLt

theorem inputs (f : FixedWire.Fields s w) (e : LayerDraw.Input s l p)
    (d : LayerDraw.Decoded s t l x v) (r : LayerCheck.Ready s t o l v) :
    Plain.Input s t o l v (marks w l) := by
  have read := Plain.fromFields e d r (plain f l)
  have same (i : Nat) (hi : i < (layer l.val).plain) :
      Plain.marks s l i = marks w l i := by
    obtain ⟨h,eq⟩ := mark f l i hi
    simp only [Plain.marks,marks,dif_pos h,eq]
  refine ⟨r,e.bound,⟨?_,?_,?_⟩⟩
  · intro i hi
    rw [← same i hi]
    exact read.marks.low i hi
  · intro i hi
    rw [← same i hi]
    exact read.marks.mid i hi
  · intro i hi
    rw [← same i hi]
    exact read.marks.high i hi

end Alias29.U2752.Verifier.LayerFields
