import SignLogOwnerOpening2752
import SignLogOwnerBuffers2752
import SignLogOwnerTyped2752

/-! A pair of selected offers. Transfer the owner sibling bounds
and head ranges using only the fields observed on this visit. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.SignerLog.Scan.TargetStages (Buffers)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening (Typed)
open Uniform2752.Digest (Place)
open PathWire (profile owner ownerRow observed slot ownerStart ownerNode Siblings
  Header Linked MenuLinks ZeroPads)
open Stores.OwnerOffer (regs query Pair)
open Stores.OwnerOffer.Callback (Done)
open OwnerCodec (tip)
open OwnerFinish (OpeningReads Ranges input)
open PackValue (triple)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {s t u v d old : MachineState} {p : Place} {a : BitVec 256}
    {hash : Hash}

namespace Attached.Route.Records
local notation "row" => ownerRow a (profile p)
local notation "leftPairs" => observed (profile p) row s
local notation "rightPairs" => observed (profile p) row u

theorem owner_small (f : Records p a old d s) (bound : f.Bounded)
    (same : ∀ q, q ≤ OwnerPath.top (owner (profile p)) →
      ownerNode (profile p) row rightPairs u q = ownerNode (profile p) row leftPairs s q) :
    Siblings (profile p) row rightPairs u := by
  intro q hq
  rw [same q hq]
  exact f.bounded_iff.mp bound (slot (ownerStart (profile p) + q)) _
    (.inr (.inr ⟨q,hq,rfl,rfl⟩))

theorem paired (f : Records p a old d s)
    (buf : Buffers (profile p) row u)
    (first : Done (OwnerFinish.tree (owner (profile p))) s t (hash (query s)))
    (second : Done (OwnerFinish.tree (owner (profile p))) u v (hash (query u)))
    (hit : t.getReg .x10 = 1) (hit' : v.getReg .x10 = 1)
    (pair : Pair (regs s)) (pair' : Pair (regs u))
    (header : Header s) (header' : Header u)
    (links : Linked (profile p) row s) (links' : Linked (profile p) row u)
    (menu : MenuLinks (tip row leftPairs s)) (menu' : MenuLinks (tip row rightPairs u))
    (small : f.Bounded) (pads : ZeroPads old)
    (ok : Ranges (input row leftPairs s (hash (query s))))
    (same : ∀ q, q ≤ OwnerPath.top (owner (profile p)) →
      ownerNode (profile p) row rightPairs u q = ownerNode (profile p) row leftPairs s q)
    (fixed : ∀ i, i < 48 → i ≠ 2 → i ≠ 3 → triple u.mem i = triple s.mem i)
    (reads : OpeningReads (tip row leftPairs s) (tip row rightPairs u)
      (hash (query s)) (hash (query u))) :
    Typed t ∧ Typed v := by
  refine ⟨f.typed_return ?_ first hit pair header links menu small pads ok,
    buf.path.typed header' second hit' pair' links' menu' (f.owner_small small same)
      (reads.ranges buf.empty ok fixed)⟩
  exact caller_iff.mpr rfl

#print axioms owner_small
#print axioms paired
end Attached.Route.Records
end Alias29.U2752.Signer.Scan
