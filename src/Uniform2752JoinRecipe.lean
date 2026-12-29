import Uniform2752JoinVisit
import Uniform2752JoinLeafDet

/-! A concrete recipe for the lower visit price, closing over the
seed at 24 and 16. The tree word is read off the place. The leaf
preparation is the one the leaf builder leaves for that seed, tree
and hash; it is well defined under the named inputs `LeafDet` and
`LeafFlags` of Uniform2752JoinLeafDet. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer (Tree)
open Uniform2752.Digest (Place)
open JoinSweep (CleanHeap LeafInputs)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical

variable {seed : BitVec 128} {q : Hash} {p : Place} {l : Layer} {a : BitVec 256}
  {s u : MachineState} {A : Word → Prop} {old decoded : MachineState} {n b : Nat}

def prep (seed : BitVec 128) (q : Hash) (p : Place) (l : Layer) : Tree.Prepare :=
  if h : LeafFunction seed q p l then Classical.choose h else fun _ _ => (0,fun _ => 0)

/-- The recipe does not look at the answer. -/
def recipe (seed : BitVec 128) : Recipe :=
  fun q p _ l => (⟨Tip.JoinTip.layer l,treeWord p l⟩,prep seed q p l)

theorem LeafLoaded.tree (out : LeafLoaded l q s u) : u.getMem 0xb2008 = s.getReg .x11 := by
  obtain ⟨a,_,_,enter,_,_,built⟩ := out
  exact (built.fixed 0xb2008 (by unfold LowerLeaf.All.Protected; decide)).trans enter.index

theorem prep_eq (fn : LeafFunction seed q p l) : prep seed q p l = Classical.choose fn := by
  unfold prep
  rw [dif_pos fn]

theorem recipe_inputs (fn : LeafFunction seed q p l) (entry : Seeded seed p l s)
    (out : LeafLoaded l q s u) :
    LeafInputs l q u (recipe seed q p a l).1 (recipe seed q p a l).2 := by
  refine ⟨(out.tree).trans entry.tree,?_⟩
  change Triples l q u (prep seed q p l)
  rw [prep_eq fn]
  exact Classical.choose_spec fn s u entry out

theorem leaves_recipe (fn : LeafFunction seed q p l) (entry : Seeded seed p l s) :
    Leaves q l s (fun v => LeafInputs l q v (recipe seed q p a l).1 (recipe seed q p a l).2)
      (LowerLeaf.All.blocksJ l) := by
  intro c enter
  obtain ⟨v,k,run,price,ret,out⟩ := leafLoaded q l entry.stack c enter
  exact ⟨v,k,run,price,ret,recipe_inputs fn entry out⟩

theorem _root_.Alias29.U2752.Signer.Scan.Attached.Route.Request.seeded (req : Request A old decoded p n b l s)
    (key : s.getMem 24 ++ s.getMem 16 = seed) : Seeded seed p l s := by
  refine ⟨key,?_,req.base⟩
  rw [req.treeIndex,req.fields 4320 (by unfold Route.Fields; decide),req.coords.packed]
  rfl

/-- `clean_visit_piece` at the concrete recipe. The price depends on
the seed, hash, place, answer and layer only. -/
theorem clean_recipe_piece (req : Request A old decoded p n b l s)
    (ok : ∀ x, A x → Safe x) (covers : ∀ x, CountCell x → A x)
    (tab : allCounts (Bitmap.mem old))
    (key : s.getMem 24 ++ s.getMem 16 = seed) (det : LeafDet seed q p l)
    (flags : LeafFlags seed q p l)
    (clean : CleanHeap l q (recipe seed q p a l).1 (recipe seed q p a l).2) :
    PaidSign.Piece image q (fun t => Report A p l s t ∧ Preserved s t) s
      (visitPrice (recipe seed) (LowerLeaf.All.blocksJ l) l q p a) :=
  clean_visit_piece req ok covers tab (leaves_recipe (leafFunction det flags) (req.seeded key)) clean

#print axioms LeafLoaded.tree
#print axioms recipe_inputs
#print axioms leaves_recipe
#print axioms Route.Request.seeded
#print axioms clean_recipe_piece
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
