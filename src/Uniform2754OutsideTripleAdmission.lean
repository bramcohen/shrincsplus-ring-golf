import Uniform2754OutsideTripleCalendar
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

def outsideTests (j : ℕ) (m : Probe → Prop) :=
  ¬(∀ b,m (.early j b)) ∧
  (∀ i < j,∀ b,m (.early i b)) ∧
  (∀ i,j < i → i<44 → ∀ ys : List Bool,ys.length=45-i → m (.later i ys)) ∧
  (∀ i,m (.last i))

variable {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket) (a : Bucket n)

theorem admissionOutside (hj : j ≤ 27) (v : Names n) :
    pins j k a r v ↔ outsideTests j (collect k j r a) ∧ ∀ h,assigned k j r v h (a h) := by
  rw [admission]
  constructor
  · rintro ⟨⟨_,miss,past,later,last,_⟩,u⟩
    exact ⟨⟨miss,past,fun i l => later i l.le,last⟩,u⟩
  rintro ⟨⟨miss,past,later,last⟩,u⟩
  let f := firstFrame k r j
  let p := Event.tapes k a
  have l : f.marker p (j+1) (far v.1) 0 (v.2 0) := (u _).1 rfl
  have m : f.marker p (j+1) 1 1 (v.2 1) := (u _).2.1 rfl
  have h : f.marker p (j+1) (near v.1) (size (near v.1)) (v.2 2) := (u _).2.2 rfl
  refine ⟨⟨by omega,miss,past,?_,last,(allBlocked k j r a).mpr ?_⟩,u⟩
  · intro i lo hi
    rcases lo.eq_or_lt with eq|lt
    · subst i
      apply (laterSome k _ r a le_rfl hi).mpr
      left
      rw [show 45-j = (43-j)+2 by omega]
      exact calendarJoined (s:=v.1) l m h _
    exact later i lt hi
  rw [min_eq_left (by omega : 11 ≤ 45-j)]
  exact calendarBlocked (s:=v.1) l m h

#print axioms admissionOutside
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
