import SignLogRetainedModuli2752

/-! See SignLogRetainedModuli2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open PathWire (profile observed)
open PathWire.Selected (Offer Opp Tail)
open Stores.OwnerOffer (query)
open Stores.OwnerOffer.Callback (Done)
open Uniform2752.Digest (Accepted pick layout good)
open Uniform2752.GiveUp.Phys.LogCapPrefix
open Verifier.Descriptors (profileIndex)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
attribute [local irreducible] msg Alias29.Contest.SaltWire.index
open Attached.Route (HeadFrame HeadTrail OwnerInputs)
open PathWire (Span)
open Alias29.Images.FieldTree (Node InMerkle)
open Verifier.Reference.Selected (leafWord)
variable {x : Paid} {d w u z a b s t i : MachineState} {y : ℕ}
open Verifier.PathBudget (width start repeats handoff)
open PathWire (slot topCount ownerStart owner ownerNode lowerNode topNode)
variable {j : Fin 36} {m : ℕ}
open Attached (Layer lower)
open Attached.Route (Picked depth row)
open Uniform2752.Digest (Place)
open Alias29.U2752.LogHeap.Logical.Traverse (walkMod)
variable {r : Retained x d w z s i}

theorem ArchiveAt.tags {p : Place} {l : Layer} {h : Hash} {pairs : Lower.Pairs}
    (hist : ArchiveAt h p l s t) (pick : Picked p l pairs t)
    (hm : m < width (profile p) (lowerGroup (lower l)))
    (pos : j.val = (Verifier.PathBudget.start (profile p) (lowerGroup (lower l))).val + m) :
    ∃ b, StoredTag (packCell t (Lower.chosen (lower l) (Attached.Route.row p l) (m+1) pairs))
        (Wire.pathMod (profile p) j) b ∧
      StoredTag (BitVec.ofNat 128 (readSibling t
        (Lower.sibling (lower l) (Attached.Route.row p l) (m+1) pairs))) (Wire.pathMod (profile p) j) b := by
  obtain ⟨I,G,_,_,_,_,_,_,arc,_,v,hit,view⟩ := hist
  have lim : m+1 ≤ depth p l := by
    have eq : depth p l = PathWire.count (profile p) (lower l) := by
      cases l with
      | ht0 => exact PathWire.lower_count p .ht0
      | ht1 => exact PathWire.lower_count p .ht1
      | ht2 => exact PathWire.lower_count p .ht2
    rw [eq,← (lowerLayout _ _).1]
    exact hm
  obtain ⟨b,left,right⟩ := arc.selectedTags hit view pick (by omega : 1 ≤ m+1) lim
  rw [pack_read,← walkMod p l hm pos,Lower.chosen,Lower.sibling]
  split
  · exact ⟨b,left,right⟩
  · exact ⟨b,right,left⟩

theorem KeptHead.lowerCompared (head : KeptHead r) (l : Lower.Layer) :
    Compared r (lowerGroup l) := by
  intro m hm j pos
  rw [r.idx] at hm pos ⊢
  intro _
  cases l with
  | ht0 => exact head.stages.zero.archive.tags head.stages.pickZero hm pos
  | ht1 => exact head.stages.one.archive.tags head.stages.pickOne hm pos
  | ht2 => exact head.stages.two.archive.tags head.stages.pickTwo hm pos

theorem KeptHead.lowerMatched (head : KeptHead r) (l : Lower.Layer) :
    MatchedAt r (lowerGroup l) (r.nodes (lowerGroup l)) :=
  (head.lowerCompared l).matched

theorem KeptHead.allMatched (head : KeptHead r)
    (first : MatchedAt r 0 (r.nodes 0)) (last : MatchedAt r 4 (r.nodes 4)) :
    ∀ g, MatchedAt r g (r.nodes g) := by
  intro g
  have five : ∀ v : Fin 5, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by decide
  rcases five g with rfl|rfl|rfl|rfl|rfl
  · exact first
  · exact head.lowerMatched .ht0
  · exact head.lowerMatched .ht1
  · exact head.lowerMatched .ht2
  · exact last

#print axioms ArchiveAt.tags
#print axioms KeptHead.lowerCompared
#print axioms KeptHead.lowerMatched
#print axioms KeptHead.allMatched
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
