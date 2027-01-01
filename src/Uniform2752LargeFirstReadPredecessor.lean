import Uniform2752LargeFirstReadDistinct

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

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

#print axioms run_separation
#print axioms predecessor
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
