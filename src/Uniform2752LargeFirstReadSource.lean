import Uniform2752LargeFirstReadMixed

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

theorem entries_zero :
    univ.image (p.entering k t r S c labels x y fallback 0) = S :=
  (p.entering_lineup k t r S c labels x y fallback v ok 0).2.1.trans ok.start

theorem entry_source (l : Fin q) (hl : l ∈ S) :
    ∃ i : Entries t, (visit (.inl i)).start = 0 ∧ name (.inl i) = l := by
  rw [← p.entries_zero k t r S c labels x y fallback v ok] at hl
  obtain ⟨i,_,e⟩ := mem_image.mp hl
  exact ⟨⟨0,i⟩,rfl,e⟩

theorem entry_link (i : Entries t) :
    ((visit (.inl i)).start = 0 ∧ (visit (.inl i)).src = ((Event.path k r).site 0).val ∧
      name (.inl i) ∈ S) ∨
    ∃ a, name a = name (.inl i) ∧ (visit a).finish = (visit (.inl i)).start ∧
      (visit a).dst = (visit (.inl i)).src := by
  by_cases zero : i.1 = 0
  · rcases i with ⟨z,i⟩
    change z = 0 at zero
    subst z
    refine Or.inl ⟨rfl,rfl,?_⟩
    have mem := mem_image_of_mem (p.entering k t r S c labels x y fallback 0) (mem_univ i)
    rw [p.entries_zero k t r S c labels x y fallback v ok] at mem
    exact mem
  obtain ⟨a,_,eq,endAt,site⟩ :=
    p.predecessor k t r S c labels x y fallback v ok i (by omega)
  exact Or.inr ⟨a,eq,endAt,site⟩

#print axioms entry_link
#print axioms entry_source
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
