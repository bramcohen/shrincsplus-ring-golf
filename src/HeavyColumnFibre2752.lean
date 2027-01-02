import HeavyColumnClip2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower.Exchange


open _root_.Short2755.Primary.RootGame.Alias29
open Contacts PhysicalRanks Reentry
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

variable {L : Type} [Fintype L] [DecidableEq L] {c n : ℕ}
  (k : Fin 3) (w : Trials L → ℚ) (d : Fin n → ↥shifts) (e : ListKey L c n)

abbrev All (L : Type) := Unit ⊕ L

def fibre (a : All L → Core k) (y : Strip (All L)) (o : All L → Event.Other k)
    (u : All L → Bool) : Finset (Trials L) :=
  univ.filter fun v =>
    (drawAll k (All L) v).1 = a ∧ (drawAll k (All L) v).2.1 = y ∧
    (drawAll k (All L) v).2.2.1 = o ∧
    (∀ i, (∀ j, names e j ≠ i) → Event.turn (v i) 44 = u i) ∧
    leftNames e = centers k v ∧ aligned k (names e) (target k v).x d v

def envelope : ChargeAt k (All L) := fun a y o u =>
  (insert (0:ℚ) ((fibre k d e a y o u).image w)).max' (by simp)

theorem envelope_nn (a y o u) : 0 ≤ envelope k w d e a y o u :=
  le_max' _ _ (mem_insert_self _ _)

theorem realizes (a y o u) (h : 0 < envelope k w d e a y o u) :
    ∃ v ∈ fibre k d e a y o u, w v = envelope k w d e a y o u := by
  have m : envelope k w d e a y o u ∈ insert 0 ((fibre k d e a y o u).image w) :=
    max'_mem _ _
  exact mem_image.mp ((mem_insert.mp m).resolve_left h.ne')

theorem maximum (v : Trials L) (home : leftNames e = centers k v)
    (sites : aligned k (names e) (target k v).x d v) :
    w v ≤ observed k (envelope k w d e) v := by
  unfold observed envelope
  apply le_max'
  exact mem_insert_of_mem (mem_image_of_mem w
    (mem_filter.mpr ⟨mem_univ _,rfl,rfl,rfl,fun _ _ => rfl,home,sites⟩))

theorem envelope_blind : blind k (names e) (envelope k w d e) := by
  intro a y o u v same
  have eq : fibre k d e a y o u = fibre k d e a y o v := by
    apply filter_congr
    intro t _
    have last : (∀ i, (∀ j, names e j ≠ i) → Event.turn (t i) 44 = u i) ↔
        (∀ i, (∀ j, names e j ≠ i) → Event.turn (t i) 44 = v i) :=
      ⟨fun h i hi => (h i hi).trans (same i hi),fun h i hi => (h i hi).trans (same i hi).symm⟩
    simp only [last]
  simp only [envelope,eq]

#print axioms envelope_nn
#print axioms realizes
#print axioms maximum
#print axioms envelope_blind
end GuardPower.Exchange
end
end Uniform2752.Heavy.Middle
