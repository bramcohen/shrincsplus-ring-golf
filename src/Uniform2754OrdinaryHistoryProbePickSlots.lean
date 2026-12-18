import Uniform2754OrdinaryHistoryProbePickCombine
import Uniform2754OrdinaryHistoryDrawMenus
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

variable (J due : Fin 4 → ℕ) (rule : Fin 4 → ℕ → ℕ → Move) (n : ℕ)
  (S : Finset H)

def stackRun : List (Fin 4) → Bundle H
  | [] => unit
  | d::ds => join (run (J d) (catalogue d (J d)) (rule d) n
      (Draws.ceiling (J d) (catalogue d (J d))) S (due d)) (stackRun ds)

def stackQuotes : List (Fin 4) → Scheme
  | [] => fun f => f vacant
  | d::ds => chain (stages (J d) (catalogue d (J d)) (rule d) n
      (Draws.ceiling (J d) (catalogue d (J d))) (due d)) (stackQuotes ds)

def offered : List (Fin 4) → Finset Wide.Ticket
  | [] => ∅
  | d::ds => catalogue d (J d) ∪ offered ds

theorem atSlot {t : Wide.Ticket} {d : Fin 4} {j : ℕ} (h : t ∈ catalogue d j) : t.d=d := by
  obtain ⟨i,_,e⟩ := mem_biUnion.mp h
  split at e
  · obtain ⟨x,_,rfl⟩ := mem_image.mp e
    rfl
  simp at e

theorem atList {t : Wide.Ticket} {ds : List (Fin 4)} (h : t ∈ offered J ds) : t.d ∈ ds := by
  induction ds with
  | nil => simp [offered] at h
  | cons d ds ih =>
    rw [offered,mem_union] at h
    exact List.mem_cons.mpr (h.imp atSlot ih)

theorem stackOK (ds : List (Fin 4)) (nodup : ds.Nodup) :
    PricesAt (stackRun J due rule n S ds) (offered J ds) S (stackQuotes J due rule n ds) := by
  induction ds with
  | nil =>
    rw [stackRun,offered,stackQuotes]
    exact ⟨fun f => (evalUnit f).trans (nothing S f).symm,fun _ _ => rfl,
      fun _ _ h => h _ (respectsEmpty _)⟩
  | cons d ds ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nodup
    rw [stackRun,offered,stackQuotes]
    apply PricesAt.combine (slotOk _ _ _ _ _ _ _) (ih b)
    exact disjoint_left.mpr (fun t h e => a ((atSlot h) ▸ atList J e))

#print axioms stackOK
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
