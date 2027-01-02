import HeavyPhysicalPath2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

attribute [local irreducible] Finset.univ
set_option maxRecDepth 12000

abbrev Timeline := Fin 11 → Entry

def onPath (k : Fin 3) (q j : ℕ) (f : Timeline) (a : Bucket q) (r : Ticket) :=
  deepAt j k q a r ∧ allowed (physical k q) a r ∧ physicalPath k a r j = f

def chosen (k : Fin 3) (j : ℕ) (b : Bool) (e : ℕ) (p : Rates) :=
  univ.filter (fun f : Timeline =>
    MiddleBand.bracket (endpoints false b) (maximum (schedule k j p).stages f) e)

theorem chosen_eq (k : Fin 3) (j : ℕ) (b : Bool) (e : ℕ) (p p' : Rates) :
    chosen k j b e p = chosen k j b e p' := by
  have eq (f : Timeline) :
      maximum (schedule k j p).stages f = maximum (schedule k j p').stages f := by
    apply le_antisymm
    · rw [maximum_le]
      exact (maximum_le (schedule k j p').stages f _).mp le_rfl
    · rw [maximum_le]
      exact (maximum_le (schedule k j p).stages f _).mp le_rfl
  simp only [chosen,eq]

theorem physical_split (k : Fin 3) (q j : ℕ) (b : Bool) (e : ℕ) (p : Rates) :
    prob q (fun a r => deepAt j k q a r ∧ atPeak k false b e a r) =
      ∑ f ∈ chosen k j b e p, prob q (onPath k q j f) := by
  rw [← prob_sum]
  unfold prob
  refine congrArg avg (funext fun a => congrArg avg (funext fun r => ?_))
  by_cases h : deepAt j k q a r ∧ atPeak k false b e a r
  · have ok : allowed (physical k q) a r := h.2.1
    have mem : physicalPath k a r j ∈ chosen k j b e p := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [peak_eq k a r _ (physical_reflects k a r ok j) j p]
      exact h.2.2
    rw [sum_eq_single_of_mem _ mem]
    · exact (if_pos h).trans (if_pos (show onPath k q j (physicalPath k a r j) a r from
        ⟨h.1,ok,rfl⟩)).symm
    · intro f _ ne
      exact if_neg fun h' => ne h'.2.2.symm
  · rw [show Masks.ind (deepAt j k q a r ∧ atPeak k false b e a r) = 0 from if_neg h]
    symm
    refine sum_eq_zero fun f hf => if_neg fun h' => h ⟨h'.1,h'.2.1,?_⟩
    have hb := (mem_filter.mp hf).2
    rw [← h'.2.2,peak_eq k a r _ (physical_reflects k a r h'.2.1 j) j p] at hb
    exact hb

def costPath (k : Fin 3) (q j : ℕ) (p : Rates) (f : Timeline) :=
  path (schedule k j p).stages (start k q) (terminal (schedule k j p)) f

theorem path_cover (k : Fin 3) (q j : ℕ) (b : Bool) (e : ℕ) (p : Bool → Rates)
    (each : ∀ f, prob q (onPath k q j f) ≤ ∑ t, costPath k q j (p t) f) :
    prob q (fun a r => deepAt j k q a r ∧ atPeak k false b e a r) ≤
      ∑ t, exactBill (schedule k j (p t)) k q b e := by
  rw [physical_split k q j b e (p false)]
  apply (sum_le_sum fun f _ => each f).trans
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  rw [chosen_eq k j b e (p false) (p t)]
  exact le_rfl

#print axioms chosen_eq
#print axioms physical_split
#print axioms path_cover
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
