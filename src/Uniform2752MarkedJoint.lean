import Uniform2752MarkedParents
set_option autoImplicit false
set_option maxRecDepth 12000

namespace Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

attribute [local irreducible] Finset.univ

def boundary (k : Fin 3) (r : Ticket) (b : Fin 10) :=
  visit k (8+4*b.val) ((Event.path k r).site (8+4*b.val))

theorem boundary_rate (k : Fin 3) (r : Ticket) (b : Fin 10) :
    (boundary k r b).card * 2048 ≤ Fintype.card Ticket :=
  visit_rate k (8+4*b.val) (by omega) _ (late_ceiling _ _ (by omega))

private theorem small_eq (k : Fin 3) (r : Ticket) (b : Fin 10) (hb : ¬ b.val < 2) :
    resolution k r b = visit k (5-k.val) ((Event.path k r).site (5-k.val)) := by
  ext x
  simp only [resolution,visit,mem_filter,if_neg hb]

private theorem large_mem (k : Fin 3) (r : Ticket) (b : Fin 10) (hb : b.val < 2)
    {x : Ticket} (hx : x ∈ resolution k r b) :
    resolves (Event.path k x) (Event.path k r) 24 := by
  simpa only [resolution, mem_filter, mem_univ, true_and, if_pos hb] using hx

theorem resolution_rate (k : Fin 3) (r : Ticket) (b : Fin 10) :
    (resolution k r b).card * 512 ≤ Fintype.card Ticket := by
  by_cases hb : b.val < 2
  · refine four_rate k (Event.path k r) _ univ
      (fun x hx => ⟨mem_univ _, large_mem k r b hb hx⟩) ?_
    intro t lo hi y
    rw [univ_inter]
    exact visit_rate k t (by omega) y (late_ceiling k t (by omega))
  rw [small_eq k r b hb]
  exact visit_rate k (5-k.val) (by omega) _ (early_ceiling k)

theorem overlap_rate (k : Fin 3) (r : Ticket) (b : Fin 10) :
    (boundary k r b ∩ resolution k r b).card * (2048*512) ≤ Fintype.card Ticket := by
  by_cases hb : b.val < 2
  · refine four_rate k (Event.path k r) _ (boundary k r b) ?_ ?_
    · intro x hx
      exact ⟨(mem_inter.mp hx).1,large_mem k r b hb (mem_inter.mp hx).2⟩
    intro t lo hi y
    exact joint_rate k (8+4*b.val) t (by omega) (by omega) _ y
      (late_ceiling k _ (by omega))
  rw [small_eq k r b hb,inter_comm]
  exact joint_rate k (5-k.val) (8+4*b.val) (by omega) (by omega) _ _ (early_ceiling k)

#print axioms resolution_rate
#print axioms overlap_rate
end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
