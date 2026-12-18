import Uniform2754TransportExternalLaw
import Uniform2754TransportQueueSiteBaseHistory
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset Uniform2754.Calls
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550

/-- The private table region includes both ring rows and the owner-root calls. -/
def LocalKey (k : Cell) :=
  (∃ r : Wire.Ring, r.packet = k.val) ∨ (∃ r : Wire.Root, r.packet = k.val)

def MeasurableOn {K V : Type} (D : K → Prop) (s : Finset (K → V)) :=
  ∀ x y, (∀ k, D k → x k = y k) → (x ∈ s ↔ y ∈ s)

section Count
variable {K V : Type} [Fintype K] [DecidableEq K] [Fintype V]
def splice (D : K → Prop) (x y : K → V) := fun k => if D k then x k else y k

theorem partition_card [DecidableEq (K → V)] (D : K → Prop) (s t : Finset (K → V))
    (hs : MeasurableOn D s) (ht : MeasurableOn (fun k => ¬D k) t) :
    s.card * t.card = (s ∩ t).card * Fintype.card (K → V) := by
  let flip := fun p : (K → V) × (K → V) => (splice D p.1 p.2,splice D p.2 p.1)
  have inv : Function.Involutive flip := by
    intro p
    apply Prod.ext <;> funext k <;> by_cases h : D k <;> simp [flip,splice,h]
  have eq (p : (K → V) × (K → V)) :
      p ∈ s ×ˢ t ↔ flip p ∈ (s ∩ t) ×ˢ (univ : Finset (K → V)) := by
    simp only [mem_product,mem_inter,mem_univ,and_true]
    exact and_congr (hs _ _ (fun k h => (if_pos h).symm))
      (ht _ _ (fun k h => (if_neg h).symm))
  rw [← card_product,← card_univ,←card_product]
  refine card_bij (fun p _ => flip p) (fun p h => (eq p).mp h)
    (fun _ _ _ _ e => inv.injective e) ?_
  intro p hp
  exact ⟨flip p,(eq _).mpr (by rwa [inv p]),inv p⟩
end Count

theorem cell_local {D I S : Type} (t : Prefix D I S) (x) (r) :
    LocalKey (t.cell x r) := by
  unfold LocalKey
  cases r <;> first | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,rfl⟩

variable {K S : Type} [Fintype K] [DecidableEq K] (w : Layout K) (a : K → Accepted)
    (u : Setup K S)

omit [Fintype K] [DecidableEq K] in
theorem part_local (x) : MeasurableOn LocalKey (w.part a u x) := by
  intro T U h
  have e (r) : w.reducedAt a u x T r = w.reducedAt a u x U r :=
    congrArg label (h _ (cell_local _ _ _))
  simp only [part,mem_filter,mem_univ,observes,e]

theorem event_local : MeasurableOn LocalKey (w.event a u) := by
  intro T U h
  simp only [event,mem_biUnion,w.part_local a u _ T U h]

#print axioms partition_card
#print axioms event_local
end
end Uniform2754.Menu.Transport.QueueSite.Layout
