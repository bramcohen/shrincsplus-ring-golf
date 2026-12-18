import Uniform2754OrdinaryHistoryProbePoolReceipt
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

variable {H K J : Type} {e : H → K} (onto : Function.Surjective e)
include onto

theorem transport (P : K → Prop) : (∃ i,P (e i)) ↔ ∃ j,P j := by
  refine ⟨fun ⟨i,h⟩ => ⟨e i,h⟩,?_⟩
  rintro ⟨j,h⟩
  obtain ⟨i,rfl⟩ := onto j
  exact ⟨i,h⟩

theorem joins (a : K → Path) (n t : ℕ) (x : Site) :
    Contacts.Joined (tapesOf (a ∘ e)) n t x ↔ Contacts.Joined (tapesOf a) n t x := by
  induction n generalizing t x with
  | zero =>
    rw [Contacts.Joined,Contacts.Joined]
    exact transport onto (fun j => (a j).site t=x)
  | succ n ih =>
    rw [Contacts.Joined,Contacts.Joined]
    apply forall_congr'
    intro b
    exact or_congr (ih _ _) (transport onto (fun j =>
      step ((a j).site t) (!(a j).dir t) = step x b))

theorem relabel (r : Ranks J) (a : K → Path) (c : K → PhysicalRanks.Column) (j : K → J) (w : Path) :
    terminal r (a ∘ e) (c ∘ e) (j ∘ e) w ↔ terminal r a c j w := by
  unfold terminal
  apply and_congr
  · apply forall_congr'
    intro t
    refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
    unfold Contacts.Valid
    rw [joins onto]
    exact or_congr Iff.rfl (transport onto (fun i =>
      step ((a i).site t) (!(a i).dir t) = Sibling w t ∧ r.goal t ≤ r.helper (j i) t))
  unfold Guard
  exact and_congr
    (transport onto (fun i => GuardS (endAt (a i) (r.column (c i))) (endAt w r.last)))
    (and_congr
      (transport onto (fun i => GuardT (endAt (a i) (r.column (c i))) (endAt w r.last)))
      (or_congr
        (transport onto (fun i => GuardR (endAt (a i) (r.column (c i))) (endAt w r.last)))
        (forall_congr' fun v =>
          transport onto (fun i => GuardX (endAt (a i) (r.column (c i))) (endAt w r.last) v))))

#print axioms relabel
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
