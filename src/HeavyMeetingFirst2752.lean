import HeavyMeetingMask2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Meeting
open Read Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] (p : Tapes H) (w : Path) (s : ℕ)

def visits (l : H) := univ.filter fun i : Fin 5 => p.pos l (s+i.val) = w.site (s+i.val)

def participants := univ.filter fun l => (visits p w s l).Nonempty

theorem present {l : H} {i : ℕ} (hi : i ≤ 4) (e : p.pos l (s+i) = w.site (s+i)) :
    l ∈ participants p w s :=
  mem_filter.mpr ⟨mem_univ _,⟨⟨i,by omega⟩,mem_filter.mpr ⟨mem_univ _,e⟩⟩⟩

def start (l : ↥(participants p w s)) : Fin 5 :=
  (visits p w s l.val).min' (mem_filter.mp l.property).2

theorem start_first (l : ↥(participants p w s)) :
    first p w l.val s (start p w s l) := by
  have mem : start p w s l ∈ visits p w s l.val := min'_mem (visits p w s l.val) (mem_filter.mp l.property).2
  refine ⟨(mem_filter.mp mem).2,fun i hi eq => ?_⟩
  let j : Fin 5 := ⟨i,by omega⟩
  have le : start p w s l ≤ j := min'_le (visits p w s l.val) j (mem_filter.mpr ⟨mem_univ _,eq⟩)
  exact Nat.not_le_of_gt hi le

#print axioms present
#print axioms start_first
end Meeting
end
end Uniform2752.Heavy.Middle
