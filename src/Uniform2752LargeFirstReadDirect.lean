import Uniform2752LargeFirstReadSchedule
import Uniform2752RetainedPrefixDirect
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)
include h

open Donor

variable [Fintype I] [Fintype P] [Fintype N] [DecidableEq P] [DecidableEq N] [Subsingleton N]
    (o : Fin (Event.width k)) (base : Visits t c P N → ℚ)
    (extra : Visits t c P N → Visits t c P N → ℚ)
    (pos : ∀ z, 0 ≤ base z) (nn : ∀ z w, 0 ≤ extra z w)

theorem count_bound {n : ℕ} (hw : Event.width k ≤ 2049) (width : 2 ≤ Event.width k)
    (hq : 0 < q) (owner : o.val = ((Event.path k r).site 0).val)
    (same : ∀ i ∈ D, ∀ z, (b.tape i z).1 = o ↔ z ∈ S)
    (recover : ∀ i ∈ D, ∀ j ∈ D, b.tape i = b.tape j →
      (∀ a, b.pick a i = b.pick a j) → i = j)
    (e : Fin n ≃ Visits t c P N)
    (sorted : Monotone (fun z => priority (b.loc (e z))))
    (rates : Retained.Prefix.Rates b.loc b.pick base extra e D (Event.width k)) :
    (D.card : ℚ) / Fintype.card (Fin q → Donor.Tape45 (Event.width k)) ≤
      Retained.Prefix.share (Event.width k) q S.card * matchTotal
        (fun z => (requests o S b.loc b.pick base extra pos nn e z).record.contact) univ := by
  have chain := sorted_chain o S b.loc b.pick D e sorted (b.schedule D h o owner)
  refine chain_bound o S b.loc b.pick base extra e D pos nn hw width hq b.tape b.direction
    (fun z => (e.symm z).val) (fun _ => by simp) same ?_ ?_ chain rates
  · intro i hi j hj eq labels
    apply recover i hi j hj eq
    intro a
    simpa only [e.apply_symm_apply] using labels (e.symm a)
  intro z i hi
  exact b.witness D h i hi (e z)

end Reads
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)
include h

open Donor

variable [Fintype I] [Fintype P] [Fintype N] [DecidableEq P] [DecidableEq N] [Subsingleton N]
    (o : Fin (Event.width k)) (base : Visits t c P N → ℚ)
    (edge : Visits t c P N → Visits t c P N → ℚ)
    (pos : ∀ z, 0 ≤ base z) (nn : ∀ z w, 0 ≤ edge z w)

include pos nn in
theorem direct_count {n : ℕ} (hw : Event.width k ≤ 2049) (width : 2 ≤ Event.width k)
    (hq : 0 < q) (owner : o.val = ((Event.path k r).site 0).val)
    (same : ∀ i ∈ D, ∀ z, (b.tape i z).1 = o ↔ z ∈ S)
    (recover : ∀ i ∈ D, ∀ j ∈ D, b.tape i = b.tape j →
      (∀ a, b.pick a i = b.pick a j) → i = j)
    (A : Finset (Visits t c P N)) (E : Visits t c P N → Visits t c P N → Prop)
    (legal : ∀ a d, edge a d ≠ 0 → a ∈ A ∧ E a d)
    (e : Fin n ≃ Visits t c P N)
    (sorted : Monotone (fun z => priority (b.loc (e z))))
    (rates : Retained.Prefix.Rates b.loc b.pick base (fun d a => edge a d) e D (Event.width k)) :
    (D.card : ℚ) / Fintype.card (Fin q → Donor.Tape45 (Event.width k)) ≤
      Retained.Prefix.share (Event.width k) q S.card * Donor.direct E base edge A univ := by
  refine (b.count_bound D h o base (fun d a => edge a d) pos (fun d a => nn a d)
    hw width hq owner same recover e sorted rates).trans ?_
  exact mul_le_mul_of_nonneg_left
    (direct_bound o S b.loc b.pick base edge pos nn e A E legal)
    (by unfold Retained.Prefix.share;positivity)

end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
