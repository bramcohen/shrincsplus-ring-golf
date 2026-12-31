import SignLogOwnerSlots2752
import SignOwnerReturned

/-! At the normalized offer no earlier walk proof is available.
Use the stored slots and the actual sibling pointers instead. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Stores.OwnerOffer (Pair regs query)
open Stores.OwnerOffer.Callback (Done)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening (Typed)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {s t : MachineState} {k : Fin 4} {r : ℕ} {hash : Hash}

theorem Stored.move (slots : Stored k s) (span : Span s t) : Stored k t := by
  intro j hj
  obtain ⟨x,hx⟩ := slots j hj
  exact ⟨x,(span.keeps _ j hj).trans hx⟩

structure SavedSlots (k : Fin 4) (r : ℕ) (s : MachineState) : Prop where
  number : s.getMem 0x1900 = HT3.word k.val
  path : s.getMem 0x1908 = HT3.dst (ownerStart k)
  index : s.getMem 4368 = HT3.word r
  slots : Stored k s
  pads : ZeroPads s

theorem SavedSlots.move (f : SavedSlots k r s) (span : Span s t)
    (keep : ∀ x : Word, x ∈ [0x1900,0x1908,4368] → t.getMem x = s.getMem x) :
    SavedSlots k r t :=
  ⟨(keep 0x1900 (by decide)).trans f.number,(keep 0x1908 (by decide)).trans f.path,
    (keep 4368 (by decide)).trans f.index,f.slots.move span,span.pads.zero f.pads⟩

local notation "ps" => observed k r s

theorem SavedSlots.route (f : SavedSlots k r s) (header : Header s)
    (pair : Pair (regs s)) (links : Linked k r s) :
    OwnerFinish.Route (owner k) r (ownerStart k) ps s := by
  refine ⟨f.index,f.path,owner_room _,?_,?_,links.trail pair,
    fun _ j => links.high pair j,header.table.owner _⟩
  · rw [observed_top]
  · rw [observed_top]

theorem SavedSlots.typed (f : SavedSlots k r s) (header : Header s)
    (done : Done (OwnerFinish.tree (owner k)) s t (hash (query s)))
    (selected : t.getReg .x10 = 1) (pair : Pair (regs s))
    (links : Linked k r s) (menu : MenuLinks (OwnerCodec.tip r ps s))
    (small : Siblings k r ps s)
    (ok : OwnerFinish.Ranges (OwnerFinish.input r ps s (hash (query s)))) : Typed t := by
  obtain ⟨hit,good⟩ := done.selected_iff.mp selected
  have back := OwnerFinish.returned done hit good (f.route header pair links)
  obtain ⟨valid,sep⟩ := menu.opening header links pair
  have drawn := (OwnerFinish.selected done hit good).2
  have ready := OwnerFinish.ready done drawn valid
  have common := OwnerFinish.head_agrees done drawn valid sep ok.winning
  have values : Siblings k r ps t := by
    intro q hq
    rw [ownerNode_callback done back.trail (links.separated pair) q]
    exact small q hq
  exact stored_typed back (f.slots.move done.path_span) values (done.path_span.pads.zero f.pads)
    ready ((done.path_header 0x1900 (by decide)).trans f.number) common

#print axioms Stored.move
#print axioms SavedSlots.move
#print axioms SavedSlots.route
#print axioms SavedSlots.typed
end Alias29.U2752.Signer.Scan.PathWire
