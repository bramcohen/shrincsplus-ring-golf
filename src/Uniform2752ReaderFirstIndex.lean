import Uniform2752ReaderReadLog

/-! A successor query points to a unique first index on the short service. -/
namespace Uniform2754.Compiler.Tape.ReaderService.ReadLog
open ShrincsGolf
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

variable {sz : Sizes} {D : Type}
    (p : Service sz D) (t : Raw sz Bool) (x : D → Label)
    (o : Message → Lookup)

def stored (i : ℕ) (q : Query) := cached q ((p.machine t).run x i).1.2 ≠ none

theorem stored_next (i : ℕ) (q : Query) (h : stored p t x i q) :
    stored p t x (i+1) q := by
  unfold stored at *
  rw [PublicRun.run]
  generalize (p.machine t).run x i = z at h ⊢
  rcases z with ⟨⟨b,es⟩,r⟩
  cases b with
  | sign | done => exact h
  | ask j k =>
    simp only [PublicRun.step, Service.machine, Service.next, cached]
    split
    · simp
    · exact h

theorem stored_after {i j : ℕ} {q : Query} (h : Fresh p t x i q) (lt : i < j) :
    stored p t x j q := by
  change i+1 ≤ j at lt
  induction j, lt using Nat.le_induction with
  | base =>
    obtain ⟨k,es,r,eq,_⟩ := h
    unfold stored
    rw [PublicRun.run, eq]
    simp [PublicRun.step, Service.machine, Service.next, cached]
  | succ j _ ih => exact stored_next p t x j q ih

theorem fresh_unique {i j : ℕ} {q : Query} (h : Fresh p t x i q) (g : Fresh p t x j q) :
    i = j := by
  have miss {a : ℕ} (f : Fresh p t x a q) : ¬stored p t x a q := by
    obtain ⟨k,es,r,eq,hc⟩ := f
    simp [stored, eq, hc]
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (miss g (stored_after p t x h lt)).elim
  · exact eq
  · exact (miss h (stored_after p t x g gt)).elim

def firstIndex (q : Query) :=
  if h : ∃ i, Fresh p t x i q then h.choose else 0

theorem firstIndex_eq {i : ℕ} {q : Query} (h : Fresh p t x i q) :
    firstIndex p t x q = i := by
  have ex : ∃ j, Fresh p t x j q := ⟨i,h⟩
  rw [firstIndex, dif_pos ex]
  exact fresh_unique p t x ex.choose_spec h

def follow (link : Query → BitVec 256 → Query) (i : ℕ) :=
  match ((p.machine t).run x i).1.1 with
  | .ask q _ => firstIndex p t x (link q (response p t x i q))
  | _ => 0

theorem follow_eq (link : Query → BitVec 256 → Query)
    {i j : ℕ} {q r : Query} (hi : Fresh p t x i q) (hj : Fresh p t x j r)
    (e : link q (response p t x i q) = r) : follow p t x link i = j := by
  obtain ⟨k,es,v,eq,_⟩ := hi
  unfold follow
  rw [eq]
  exact (congrArg (firstIndex p t x) e).trans (firstIndex_eq p t x hj)

end
end Uniform2754.Compiler.Tape.ReaderService.ReadLog
