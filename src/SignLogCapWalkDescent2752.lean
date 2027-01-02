import SignPathSelected
import SignLogOwnerRow2752

/-! Follow the packed pointers without using label uniqueness or a
successful schedule. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan
open OwnerPath (chosen top)
open PathWire (owner observed ownerStart Header Linked MenuLinks)
open Stores.OwnerOffer (Pair Entry regs)
open Stores.OwnerOffer.Callback (Done Back)
open SignerLog.Scan.TargetStages.Issue.Opening (SelectedReturn)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {s t : MachineState} {k : Fin 4} {r : Nat} {v : BitVec 256}

/-- The index counts the remaining internal edges to a menu tip. -/
structure Stored (s : MachineState) (k : Fin 4) (P : Nat → Word → Prop) : Prop where
  left : P (top (owner k)) (s.getReg .x17)
  right : P (top (owner k)) (s.getReg .x18)
  entry : ∀ j x, P j x → Entry x
  down : ∀ j x, P (j+1) x →
    P j (Lower.children s x).1 ∧ P j (Lower.children s x).2

variable {P : Nat → Word → Prop}

theorem Stored.pointers (h : Stored s k P) (r : Nat) (j : Nat) (le : j ≤ top (owner k)) :
    P j (observed k r s j).1 ∧ P j (observed k r s j).2 := by
  induction le using Nat.decreasingInduction with
  | self => rw [PathWire.observed_top]; exact ⟨h.left,h.right⟩
  | of_succ j hj ih =>
    rw [← PathWire.observed_next hj]
    apply h.down
    unfold chosen
    split
    · exact ih.1
    · exact ih.2

theorem Stored.selected (h : Stored s k P) (header : Header s)
    (row : s.getMem 4368 = HT3.word r) (path : s.getMem 0x1908 = HT3.dst (ownerStart k))
    (base : ∀ x, P 0 x → MenuLinks (s.setReg .x17 x))
    (done : Done (OwnerFinish.tree (owner k)) s t v)
    (back : Back (OwnerFinish.tree (owner k)) t 1) : SelectedReturn t := by
  have pair : Pair (regs s) := ⟨h.entry _ _ h.left,h.entry _ _ h.right⟩
  have linked : Linked k r s := by
    intro j hj
    have b := h.pointers r j hj.le
    exact ⟨h.entry _ _ b.1,h.entry _ _ b.2⟩
  have tip : MenuLinks (OwnerCodec.tip r (observed k r s) s) := by
    have b := h.pointers r 0 (Nat.zero_le _)
    apply base
    unfold chosen
    split
    · exact b.1
    · exact b.2
  have route : OwnerFinish.Route (owner k) r (ownerStart k) (observed k r s) s := by
    refine ⟨row,path,PathWire.owner_room _,?_,?_,linked.trail pair,
      fun _ j => linked.high pair j,header.table.owner _⟩
    · rw [PathWire.observed_top]
    · rw [PathWire.observed_top]
  obtain ⟨hit,good⟩ := done.selected_iff.mp back.2
  exact ⟨_,_,_,_,OwnerFinish.returned done hit good route,PathWire.total k,
    OwnerFinish.ready done (OwnerFinish.selected done hit good).2
      (tip.opening header linked pair).1⟩

#print axioms Stored.pointers
#print axioms Stored.selected
end Alias29.U2752.LogCap.OwnerWalk
