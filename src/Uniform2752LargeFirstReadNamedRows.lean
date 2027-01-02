import Uniform2752LargeFirstReadSlots
import Uniform2752LargeFirstReadValidity
import Uniform2752LargeFirstExitShare
import Uniform2752LargeFirstRecordedSum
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
theorem forced_date (i : Fixed c) :
    ∃ s, c = .forced s ∧ i.1 = Cases.block s := by
  obtain ⟨z,j⟩ := i
  have pos := j.isLt
  cases c with
  | normal | free => simp [must,compulsory] at pos
  | forced s =>
    refine ⟨s,rfl,?_⟩
    change z = Cases.block s
    by_contra ne
    simp [must,compulsory,ne] at pos

theorem forced_start (i : Fixed c) (s : ℕ) (hs : s < 44) (hc : c = .forced s) :
    (p.fixedPoint k t r c x i).start = s := by
  subst c
  obtain ⟨s',he,hi⟩ := forced_date i
  cases he
  change 4*i.1.val + ((compulsory (.forced s) i.1).getD 0).val = s
  rw [hi]
  simp only [compulsory,if_true,Option.getD_some]
  change 4*(s/4%11)+s%4 = s
  omega

theorem forced_exists (s : ℕ) (hc : c = .forced s) : Nonempty (Fixed c) := by
  subst c
  exact ⟨Cases.block s,⟨0,by simp [must,compulsory]⟩⟩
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

variable (guard : P → Bool)

theorem assigned_fixed (d : Fixed c) (l : Fin q) (fallback : Fin q) :
    fixedLabel c (BoundaryFrame.assign l c) fallback d = l := by
  have pos := d.2.isLt
  unfold fixedLabel BoundaryFrame.assign
  cases he : compulsory c d.1 with
  | some _ => rfl
  | none => simp [must,he] at pos

theorem safe_at_marker (i : I) (z : P) (l : Fin q) (e : Bool)
    (labels : b.labels i = BoundaryFrame.assign l c)
    (tie : ((paths45 k (b.tape i) (b.obs z i)).site (b.point z).start).val =
      Rank.arrivalSite (Event.path k r) (b.point z).start →
      (b.point z).start < 44 ∧ b.obs z i = l ∧
      (e = true → c = .forced (b.point z).start) ∧
      decide ((paths45 k (b.tape i) (b.obs z i)).dir (b.point z).start =
        !((Event.path k r).dir (b.point z).start)) = e) : b.Safe i z := by
  intro hit
  obtain ⟨date,hl,force,bit⟩ := tie hit
  cases e with
  | false =>
    left
    generalize (paths45 k (b.tape i) (b.obs z i)).dir (b.point z).start = u at *
    generalize (Event.path k r).dir (b.point z).start = v at *
    cases u <;> cases v <;> simp_all
  | true =>
    obtain ⟨d⟩ := forced_exists _ (force rfl)
    exact Or.inr ⟨d,(forced_start (x := x) (r := r) d _ date (force rfl)).symm,
      by rw [labels,assigned_fixed,hl]⟩

end Reads
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Ordering Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
