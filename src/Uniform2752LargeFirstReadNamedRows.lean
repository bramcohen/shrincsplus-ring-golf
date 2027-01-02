import Uniform2752LargeFirstReadEndpoint
import Uniform2752LargeFirstRecordedSum

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Ordering Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {q : ℕ} {L : Type} [Fintype L] (p : Tariff) (k : Fin 3) (t : Timeline)
    (r : Ticket) (S : Finset (Fin q)) (c : Change) (labels : L → Fin 11 → Option (Fin q))
    (x : p.History k t c) (v : Fin q → Donor.Tape45 (Event.width k))
    (l : L) (y : (z : Fin 11) → Naming q t c z)

theorem active_of_names
    (names : y ∈ p.nameSet k q t r c labels x v l)
    (same : ∀ i, (v i).1 = Event.owner k r ↔ i ∈ S)
    (counts : tapeCounts (bundle45 k v) (Event.path k r) t)
    (fits : ∀ z, let C := Refresh.sameSite (bundle45 k v) (Event.path k r) z
                 (∀ i, labels l z = some i → i ∈ freshSet C) ∧
                   (labels l z).map (turn C) = compulsory c z) :
    p.Active k t r S c (labels l) x y v :=
  ⟨initial_set k r v S same,counts,fits,(mem_filter.mp names).2⟩

theorem normal_active (x₀ : p.History k t .normal)
    (y₀ : (z : Fin 11) → Naming q t .normal z)
    (names : y₀ ∈ p.nameSet k q t r .normal (fun (_ : Unit) _ => none) x₀ v ())
    (same : ∀ i, (v i).1 = Event.owner k r ↔ i ∈ S)
    (counts : tapeCounts (bundle45 k v) (Event.path k r) t) :
    p.Active k t r S .normal (fun _ => none) x₀ y₀ v := by
  apply p.active_of_names k t r S .normal (fun (_ : Unit) _ => none) x₀ v () y₀ names same counts
  intro z
  simp [compulsory]

theorem normal_no_fixed (d : Fixed .normal) : False := by
  obtain ⟨_,bad,_⟩ := forced_date d
  cases bad

#print axioms active_of_names
#print axioms normal_active
#print axioms normal_no_fixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
