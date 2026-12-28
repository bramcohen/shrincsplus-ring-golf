import Uniform2752JoinInstalledHeader
import Uniform2752JoinCold

/-! The frame installer preserves the entire leaf input area. Read
the installed metadata at slot zero, before any producer runs. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
open Uniform2752.JoinHeap Uniform2752.JoinProducer
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

variable {l : Layer} {s : MachineState} {j : Nat}
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Metadata)
variable {t : MachineState} {T : Tree}

theorem producer_tree (T : Tree) (j : Nat) : (T.producer j).tree = T.tree := by
  unfold Tree.producer
  split
  · split <;> rfl
  · rfl

def tripleBase (l : Layer) (j : Nat) := w (0x80000 + 72*leaf (layer l) j)

theorem triple_range (lo : count l/2 ≤ j) (hi : j < count l) :
    0x80000 ≤ (tripleBase l j).toNat ∧ (tripleBase l j).toNat+72 ≤ 0x92000 := by
  have := layer_count l
  have := leaf_lt (t := layer l) (j := j) (by omega) (by omega)
  rw [tripleBase,small (by omega)]
  omega

theorem triple_mem (ready : LowerFrames.Ready l s t) : JoinBand.Band s t 0x80000 0x92000 := by
  intro z lo hi valid
  have addr : (alignToDword (w z)).toNat = z-z%8 := by
    rw [alignToDword_toNat,small (by omega)]
  have keep : t.getMem (alignToDword (w z)) = s.getMem (alignToDword (w z)) := by
    apply ready.mem
    · intro e;rw [e] at addr;change 0x2008 = _ at addr;omega
    · intro e;rw [e] at addr;change 0xb2010 = _ at addr;omega
    · left;unfold base;omega
  rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,keep]

theorem initial_metadata (ready : LowerFrames.Ready l s t) (hl : T.layer = layer l)
    (tree : s.getMem 0xb2008 = T.tree) (lo : count l/2 ≤ j) (hi : j < count l) :
    Metadata t l j 0 (T.producer j) (tripleBase l j) := by
  have eq := layer_count l
  have := sizes (layer l)
  have lt := leaf_lt (t := layer l) (j := j) (by omega) (by omega)
  have h := ready.read j (by omega) hi
  have row := empty_list h hi
  refine ⟨row.first,by rw [row.last];rfl,row.limit,(left_read h hi).trans (if_neg (by omega)),
    parent_read h hi,label_read (ready.read _ (by omega) (by omega)),?_,?_,row.out,?_⟩
  · rw [header_read h];exact tip_header hl lo hi
  · rw [tip_pointer h lo hi,tripleBase,small (by omega)]
  · rw [ready.index,tree,producer_tree]

#print axioms triple_range
#print axioms triple_mem
#print axioms initial_metadata
end
end Alias29.U2752.JoinSweep
