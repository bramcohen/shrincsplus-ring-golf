import Uniform2752JoinBatchFinal
import Uniform2752JoinRecipe

/-! The lower visit at the seed read from the request state.
The same price covers the clean execution and physical recovery.
Only determinism and the flag bounds for the leaf builder remain as
leaf hypotheses. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
noncomputable section
set_option autoImplicit false

variable {seed : BitVec 128} {q : Hash} {p : Place} {l : Layer} {a : BitVec 256}
  {s : MachineState} {A : Word → Prop} {old decoded : MachineState} {n b : Nat}

theorem lazy_recipe_piece (req : Request A old decoded p n b l s)
    (ok : ∀ x, A x → Safe x) (covers : ∀ x, CountCell x → A x)
    (tab : allCounts (Bitmap.mem old))
    (key : s.getMem 24 ++ s.getMem 16 = seed) (det : LeafDet seed q p l)
    (flags : LeafFlags seed q p l) :
    PaidSign.Piece image q (fun t => Report A p l s t ∧ Preserved s t) s
      (visitPrice (recipe seed) (LowerLeaf.All.blocksJ l) l q p a) :=
  lazy_piece req ok covers tab (leaves_recipe (leafFunction det flags) (req.seeded key))

#print axioms lazy_recipe_piece
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
