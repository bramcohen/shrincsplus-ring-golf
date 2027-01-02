import SignPadsLaunch
import HT3Coeff2752

/-! The values produced by the signer's executed leaf builder, at the
first seek and at subsequent boundaries that keep both output arrays. -/

namespace Alias29.U2752.HT3.Launch
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {h : Hash} {sk : SecretKey} {s z : MachineState}
  {i j n c f : Nat}

/-- The saved index and the packet tree word agree. The same fixed
HASH drives both the machine and the ideal list of 412 leaves. -/
structure LeafValues (sk : SecretKey) (h : Hash) (s : MachineState) : Prop where
  index : s.getMem 0xb2008 = 0
  tree : s.getMem 0x2008 = 0
  outputs : ∀ f < 412, HT3Coeff.Output s f ((evalWithAnswerFn h (Top.leaves sk)).getD f [])

theorem LeafReturn.values (r : LeafReturn sk h z s n c) : LeafValues sk h s := by
  obtain ⟨v, t, _, _, leaves, _, _, _, _, _, _, above, below⟩ := r.trace
  have kept : HT3Coeff.Kept t s 412 :=
    ⟨above.kept, fun q lo hi => below q (.inr (by omega))⟩
  refine ⟨r.index, r.tree, ?_⟩
  intro f hf
  rw [HT3Coeff.leaf_eq _ _ hf]
  have done : LeafAll.Returned .sign h (Alias29.Images.Tree.seed128 sk) v t := leaves
  exact (HT3Coeff.returned done hf).keep kept hf le_rfl

/-- One actual mark store and the split words still present at the cut. -/
theorem LeafValues.visit (a : LeafValues sk h s) (marks : Retained.Range h z s 0 389340 n)
    (hf : f < 412) (hi : i < 22) (hj : j < Top.width i) :
    let lf := (evalWithAnswerFn h (Top.leaves sk)).getD f []
    ∃ w, Retained.Visit h z s n f i j w ∧ Retained.read s (LeafMark.index f i j) =
      Retained.live w ∧ Retained.live w = HT3Disclose.record ((lf.getD i []).getD j 0) := by
  have last : j ≤ LeafMark.last i := by rw [HT3Disclose.last_eq]; omega
  obtain ⟨w, store, value⟩ := Retained.all_marks marks hf hi last
  exact ⟨w, store, value,
    value.symm.trans (HT3Disclose.stored_iff.mp ((a.outputs f hf).bank i hi j hj))⟩

#print axioms LeafReturn.values
#print axioms LeafValues.visit
end Alias29.U2752.HT3.Launch
