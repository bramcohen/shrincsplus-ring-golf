import SignMenuRouteKeyed
import Uniform2752JoinLazyRecipe

/-! The lower calls charged at the concrete recipe price for the seed
in the live state. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open LowerCall (recipe LeafDet LeafFlags visitPrice lazy_recipe_piece)
set_option autoImplicit false

variable {A : Word → Prop} {old : MachineState} {p : Place} {n b : Nat} {q : Hash}
  {seed : BitVec 128}

/-- The budget of each lower call: its visit price at the seed's recipe. -/
noncomputable def recipeBudget (seed : BitVec 128) (q : Hash) (p : Place) (l : Layer) : Nat :=
  visitPrice (recipe seed) (LowerLeaf.All.blocksJ l) l q p 0

theorem calls_recipe (key : old.getMem 24 ++ old.getMem 16 = seed)
    (ok : ∀ x, A x → LowerCall.Safe x) (covers : ∀ x, CountCell x → A x)
    (tab : allCounts (Bitmap.mem old))
    (det : ∀ l, LeafDet seed q p l) (flags : ∀ l, LeafFlags seed q p l) :
    Calls.keyed q (recipeBudget seed q p) A old p n b := by
  intro decoded l s req keyed
  exact lazy_recipe_piece req ok covers tab (keyed.key.trans key) (det l) (flags l)

#print axioms calls_recipe
end Alias29.U2752.Signer.Scan.Attached.Route
