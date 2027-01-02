import Uniform2752LargeFirstReadTimes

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

#print axioms run_distinct
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
