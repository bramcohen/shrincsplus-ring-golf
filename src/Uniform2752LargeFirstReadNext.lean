import Uniform2752LargeFirstReadDepartures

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


theorem center_finish (w : Path) (s d : ℕ)
    (eq : (Rank.releaseSite w s d).val = (w.site (s+min 4 (d+1))).val) :
    s + min 4 (d+1) = s+4 := by
  by_cases lt : d < 4
  · rw [Rank.releaseSite,if_pos lt,min_eq_right lt,← Nat.add_assoc,w.follows] at eq
    cases hd : w.dir (s+d) <;> simp [step,hd] at eq <;> omega
  omega

local notation "visit" => p.runPoint k t r c x

theorem center_end (a : Runs t c) (stay : ¬ p.departs k t r c x a) :
    (visit a).finish = 4*((runBlock t c a).val+1) := by
  have eq := not_ne_iff.mp stay
  rw [Nat.mul_succ]
  rcases a with i|i|i
  · exact center_finish (Event.path k r) _ (Rank.entryEnd (f := compulsory c i.1)
      (Event.path k r) (4*i.1.val) (x i.1).2 i.2) eq
  · exact center_finish (Event.path k r) _ (Rank.extraEnd (f := compulsory c i.1)
      (Event.path k r) (4*i.1.val) (x i.1).2 i.2) eq
  exact center_finish (Event.path k r) _ (Rank.fixedEnd (f := compulsory c i.1)
    (Event.path k r) (4*i.1.val) (x i.1).2 i.2) eq

variable (ok : p.Active k t r S c labels x y v)
include ok

local notation "name" => p.runLabel k t r S c labels x y fallback

theorem next_entry (a : Runs t c) (stay : ¬ p.departs k t r c x a) (early : (visit a).finish < 44) :
    ∃ j : Entries t, name (.inl j) = name a ∧ (visit (.inl j)).start = (visit a).finish := by
  have stop := p.center_end k t r c x a stay
  let z : Fin 11 := ⟨(runBlock t c a).val+1,by omega⟩
  have hit := (p.run_witness k t r S c labels x y fallback v ok a).2.1.trans
    (not_ne_iff.mp stay)
  rw [stop] at hit
  have mem : name a ∈ Refresh.sameSite (bundle45 k v) (Event.path k r) z 0 :=
    mem_filter.mpr ⟨mem_univ _,Fin.ext hit⟩
  rw [← (p.entering_lineup k t r S c labels x y fallback v ok z).2.1] at mem
  obtain ⟨i,_,eq⟩ := mem_image.mp mem
  exact ⟨⟨z,i⟩,eq,stop.symm⟩

#print axioms next_entry
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
