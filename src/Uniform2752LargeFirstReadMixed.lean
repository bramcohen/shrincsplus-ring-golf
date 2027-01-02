import Uniform2752LargeFirstReadTimes
import Uniform2752LargeFirstReadClose
import Uniform2752RetainedPrefixSorted

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

section
variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (S : Finset (Fin q)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (y : (z : Fin 11) → Naming q t c z)
    (fallback : Fin q) (v : Fin q → Donor.Tape45 (Event.width k))

variable (ok : p.Active k t r S c labels x y v)
include ok

theorem extra_not_fixed (z : Fin 11)
    (i : Fin ((t.arrivals z).val - must (compulsory c z)))
    (j : Fin (must (compulsory c z))) :
    y z i ≠ fixedLabel c labels fallback ⟨z,j⟩ := by
  have mem := ok.names z
  simp only [blockNames,dif_pos (ok.counts z).1.symm,mem_filter,mem_univ,true_and] at mem
  have im := mem.1.2
  have hf : labels z = some (fixedLabel c labels fallback ⟨z,j⟩) :=
    p.fixed_eq k t r S c labels x y fallback v ok ⟨z,j⟩
  rw [hf,Ordering.additional] at im
  exact (mem_erase.mp (im ▸ mem_image_of_mem (y z) (mem_univ i))).1

theorem entry_not_fixed (z : Fin 11) (i : Fin (t.state z.castSucc).1.val)
    (j : Fin (must (compulsory c z))) :
    p.entering k t r S c labels x y fallback z i ≠ fixedLabel c labels fallback ⟨z,j⟩ := by
  have h := (p.entering_lineup k t r S c labels x y fallback v ok z).2.2.2
  obtain ⟨_,inc⟩ := h.fixed _ (p.fixed_eq k t r S c labels x y fallback v ok ⟨z,j⟩)
  intro e
  have atStart := (h.entries i).start
  rw [e] at atStart
  exact inc.not_before (Nat.zero_le _) atStart

local notation "name" => p.runLabel k t r S c labels x y fallback

theorem run_distinct (a b : Runs t c) (block : runBlock t c a = runBlock t c b)
    (eq : name a = name b) : a = b := by
  rcases a with ⟨z,i⟩|⟨z,i⟩|⟨z,i⟩ <;>
    rcases b with ⟨w,j⟩|⟨w,j⟩|⟨w,j⟩ <;>
    change z = w at block <;> subst w
  · have same : i = j := (p.entering_lineup k t r S c labels x y fallback v ok z).1 eq
    rw [same]
  · exact (p.entry_extra_ne k t r S c labels x y fallback v ok z i j eq).elim
  · exact (p.entry_not_fixed k t r S c labels x y fallback v ok z i j eq).elim
  · exact (p.entry_extra_ne k t r S c labels x y fallback v ok z j i eq.symm).elim
  · have same : i = j := (p.entering_lineup k t r S c labels x y fallback v ok z).2.2.1 eq
    rw [same]
  · exact (p.extra_not_fixed k t r S c labels x y fallback v ok z i j eq).elim
  · exact (p.entry_not_fixed k t r S c labels x y fallback v ok z j i eq.symm).elim
  · exact (p.extra_not_fixed k t r S c labels x y fallback v ok z j i eq.symm).elim
  have le : must (compulsory c z) ≤ 1 := by unfold must; split <;> omega
  rw [show i = j from Fin.ext (by omega)]
end

section
variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (S : Finset (Fin q)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (y : (z : Fin 11) → Naming q t c z)
    (fallback : Fin q) (v : Fin q → Donor.Tape45 (Event.width k))

variable (ok : p.Active k t r S c labels x y v)
include ok

local notation "name" => p.runLabel k t r S c labels x y fallback
local notation "visit" => p.runPoint k t r c x

theorem run_separation (a b : Runs t c) (diff : a ≠ b) (eq : name a = name b)
    (le : (visit a).start ≤ (visit b).start) :
    runBlock t c a < runBlock t c b ∧ (visit a).finish ≤ (visit b).start := by
  have lt : runBlock t c a < runBlock t c b := by
    rcases lt_trichotomy (runBlock t c a) (runBlock t c b) with h|h|h
    · exact h
    · exact (diff (p.run_distinct k t r S c labels x y fallback v ok a b h eq)).elim
    exact (not_lt_of_ge le (lt_of_lt_of_le (p.run_times k t r c x b).2.1
      (p.run_before k t r c x b a h))).elim
  exact ⟨lt,p.run_before k t r c x a b lt⟩

theorem predecessor (i : Entries t) (pos : 0 < i.1.val) :
    ∃ a : Runs t c, (runBlock t c a).val+1 = i.1.val ∧
      name a = name (.inl i) ∧ (visit a).finish = (visit (.inl i)).start ∧
      (visit a).dst = (visit (.inl i)).src := by
  let z : Fin 11 := ⟨i.1.val-1,by omega⟩
  have prev : z.val+1 = i.1.val := by change i.1.val-1+1 = i.1.val; omega
  have h : name (.inl i) ∈ actualSet k r v (z.val+1) := by
    rw [prev]
    have e := (p.entering_lineup k t r S c labels x y fallback v ok i.1).2.1
    change p.entering k t r S c labels x y fallback i.1 i.2 ∈
      Refresh.sameSite (bundle45 k v) (Event.path k r) i.1 0
    rw [← e]
    exact mem_image_of_mem _ (mem_univ i.2)
  obtain ⟨a,ha,eq,finish,dst⟩ :=
    p.survives k t r S c labels x y fallback v ok z _ h
  rw [prev] at finish dst
  exact ⟨a,ha ▸ prev,eq,finish,dst⟩
end

section
variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (S : Finset (Fin q)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (y : (z : Fin 11) → Naming q t c z)
    (fallback : Fin q) (v : Fin q → Donor.Tape45 (Event.width k))

variable (ok : p.Active k t r S c labels x y v)
include ok

local notation "name" => p.runLabel k t r S c labels x y fallback
local notation "visit" => p.runPoint k t r c x

theorem run_close (a : Runs t c) (d : ℕ)
    (lo : (visit a).start < d) (hi : d ≤ (visit a).finish) :
    Rank.adjacent (Event.path k r) d ((paths45 k v (name a)).site d).val := by
  rcases a with i|i|i
  · have h := (p.entering_lineup k t r S c labels x y fallback v ok i.1).2.2.2.entries i.2
    exact h.close d lo.le hi
  · have h := (p.entering_lineup k t r S c labels x y fallback v ok i.1).2.2.2.extras i.2
    exact h.close d lo hi
  obtain ⟨j,h⟩ := (p.entering_lineup k t r S c labels x y fallback v ok i.1).2.2.2.fixed _
    (p.fixed_eq k t r S c labels x y fallback v ok i)
  have eq : j = i.2 := by
    have le : must (compulsory c i.1) ≤ 1 := by unfold must; split <;> omega
    exact Fin.ext (by omega)
  subst j
  exact h.close d lo hi

theorem run_gap (a : Runs t c) (d : ℕ)
    (lo : (visit a).start < d)
    (far : ¬ Rank.adjacent (Event.path k r) d ((paths45 k v (name a)).site d).val) :
    (visit a).finish < d :=
  lt_of_not_ge fun le => far (p.run_close k t r S c labels x y fallback v ok a d lo le)

theorem entry_gap (a : Runs t c) (i : Entries t)
    (hit : name a = name (.inl i)) (lo : (visit a).start < (visit (.inl i)).start)
    (hi : (visit (.inl i)).start ≤ (visit a).finish) :
    (visit a).finish = (visit (.inl i)).start ∧ (visit a).dst = (visit (.inl i)).src := by
  have diff : a ≠ .inl i := fun eq => by rw [eq] at lo; exact lt_irrefl _ lo
  have finish := le_antisymm
    (p.run_separation k t r S c labels x y fallback v ok a _ diff hit lo.le).2 hi
  have endSite := (p.run_witness k t r S c labels x y fallback v ok a).2.1
  rw [hit,finish] at endSite
  exact ⟨finish,endSite.symm.trans (p.run_witness k t r S c labels x y fallback v ok (.inl i)).1⟩
end

section
variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (S : Finset (Fin q)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (y : (z : Fin 11) → Naming q t c z)
    (fallback : Fin q) (v : Fin q → Donor.Tape45 (Event.width k))

variable (ok : p.Active k t r S c labels x y v)
include ok

local notation "name" => p.runLabel k t r S c labels x y fallback
local notation "visit" => p.runPoint k t r c x

theorem run_precedes (a b : Runs t c) (diff : a ≠ b) (eq : name a = name b)
    (le : (visit a).start ≤ (visit b).start) : preceding (visit a) (visit b) := by
  have stop := (p.run_separation k t r S c labels x y fallback v ok a b diff eq le).2
  rcases stop.lt_or_eq with lt|meet
  · exact Or.inl lt
  have dur := (p.run_times k t r c x b).2.1
  refine Or.inr ⟨meet,?_,dur⟩
  rcases b with i|i|i
  · rfl
  · have lt := lt_of_lt_of_eq (p.run_times k t r c x a).2.1 meet
    have close := p.run_close k t r S c labels x y fallback v ok a _ lt meet.ge
    rw [eq,(p.run_witness k t r S c labels x y fallback v ok (.inr (.inl i))).1] at close
    let d := (visit (.inr (.inl i))).start
    change Rank.adjacent (Event.path k r) d (Rank.arrivalSite (Event.path k r) d) at close
    unfold Rank.adjacent Rank.arrivalSite at close
    cases h : (Event.path k r).dir d <;> simp only [h,Bool.toNat_false,Bool.toNat_true] at close <;> omega
  · rfl

theorem run_apart (a b : Runs t c) (diff : a ≠ b) (eq : name a = name b) :
    preceding (visit a) (visit b) ∨ preceding (visit b) (visit a) := by
  rcases le_total (visit a).start (visit b).start with le|le
  · exact Or.inl (p.run_precedes k t r S c labels x y fallback v ok a b diff eq le)
  exact Or.inr (p.run_precedes k t r S c labels x y fallback v ok b a diff.symm eq.symm le)
end

variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (S : Finset (Fin q)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (y : (z : Fin 11) → Naming q t c z)
    (fallback : Fin q) (v : Fin q → Donor.Tape45 (Event.width k))

variable (ok : p.Active k t r S c labels x y v)
include ok

local notation "name" => p.runLabel k t r S c labels x y fallback
local notation "visit" => p.runPoint k t r c x

theorem point_run_apart (z : Interval) (pt : z.finish = z.start)
    (a : Runs t c)
    (far : ¬ Rank.adjacent (Event.path k r) z.start ((paths45 k v (name a)).site z.start).val)
    (tie : z.start = (visit a).start → (visit a).continued = true) :
    preceding z (visit a) ∨ preceding (visit a) z := by
  rcases lt_trichotomy z.start (visit a).start with lt|eq|gt
  · exact Or.inl (Or.inl (pt.trans_lt lt))
  · exact Or.inl (Or.inr ⟨pt.trans eq,tie eq,(p.run_times k t r c x a).2.1⟩)
  exact Or.inr (Or.inl (p.run_gap k t r S c labels x y fallback v ok a _ gt far))

theorem point_extra_tie (i : Extras t c) (d : ℕ)
    (miss : ((paths45 k v (name (.inr (.inl i)))).site d).val ≠
      Rank.arrivalSite (Event.path k r) d) :
    d ≠ (visit (.inr (.inl i))).start := by
  intro eq
  subst d
  exact miss (p.run_witness k t r S c labels x y fallback v ok (.inr (.inl i))).1

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
