import Uniform2754HighSourceOrderedEventSites
import Uniform2754HighSourceTurnExact

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket)

def otherParents (t : ℕ) (s : Site) := (parents s).erase ((Event.path k x).site t)

def resolving (t : ℕ) := otherParents k x t (Sibling (Event.path k x) t)
def arriving (t : ℕ) := otherParents k x t ((Event.path k x).site (t+1))
def aliases (t : ℕ) := resolving k x t ∪ arriving k x t

theorem other_card (t : ℕ) (s : Site) (b : Bool)
    (hs : step ((Event.path k x).site t) b = s) :
    (otherParents k x t s).card ≤ 1 := by
  rw [otherParents,card_erase_of_mem (mem_parents_of _ b _ hs)]
  have := parents_card s
  omega

theorem resolving_card (t : ℕ) : (resolving k x t).card ≤ 1 :=
  other_card k x t _ (!(Event.turn x t)) rfl

theorem arriving_card (t : ℕ) : (arriving k x t).card ≤ 1 :=
  other_card k x t _ (Event.turn x t) (site_succ k x t).symm

theorem aliases_card (t : ℕ) : (aliases k x t).card ≤ 2 :=
  (card_union_le _ _).trans (Nat.add_le_add (resolving_card k x t) (arriving_card k x t))

theorem arrival_bit (y : Ticket) (t : ℕ) (hoff : ¬ onS k x y t)
    (ha : onS k x y (t+1)) : Event.turn y t = !(Event.turn x t) := by
  have hn : Event.turn y t ≠ Event.turn x t := by
    intro he
    apply hoff
    unfold onS at ha
    rw [site_succ,site_succ,he] at ha
    exact step_inj _ ha
  cases a : Event.turn y t <;> cases b : Event.turn x t <;> simp_all

#print axioms arrival_bit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
