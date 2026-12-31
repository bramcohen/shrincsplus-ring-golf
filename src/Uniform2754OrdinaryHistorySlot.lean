import Uniform2754OrdinaryHistory
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {r : H → Run} {x : Row H 8}
def grant (q z : ℕ) (r : H → Run) (x : Row H 8) : Menu q z r x where
 choices := {(fun _ => none,1)}
 low := by simp
 dark := by simp
 cover := by intro o _; simp [subplan]
omit [Fintype H] in
theorem clipSum {V : Finset H} (f : H → ℕ) (c : ℕ) (h : c ≤ ∑ j ∈ V,f j) :
  c ≤ ∑ j ∈ V,min (f j) c := by
 by_cases e : ∀ j ∈ V, f j ≤ c
 · exact h.trans_eq (sum_congr rfl fun j hj => (min_eq_left (e j hj)).symm)
 push Not at e
 obtain ⟨j,hj,m⟩ := e
 exact (min_eq_right m.le).symm.le.trans
  (single_le_sum (f:=fun i => min (f i) c) (fun _ _ => Nat.zero_le _) hj)
def catalogue (d : Fin 4) (J : ℕ) : Finset Wide.Ticket :=
 (univ : Finset (Fin 9)).biUnion fun j =>
  if j.val ≤ J then
   ((Icc (0:ℤ) (Geometry.size j.val/2)).image fun a =>
     (⟨d,j.val,Wave.amount 512 10 j.val a - 2,by omega⟩ : Wide.Ticket))
  else ∅
theorem listed (d : Fin 4) (J : ℕ) (t : Wide.Ticket) (e : t.d=d)
  (l : t.j ≤ J) (a : (options 8 t.j t.n).Nonempty) : t ∈ catalogue d J := by
 obtain ⟨y,hy⟩ := a
 obtain ⟨lo,eq⟩ := mem_filter.mp hy
 have ht := t.small
 refine mem_biUnion.mpr ⟨⟨t.j,by omega⟩,mem_univ _,?_⟩
 rw [if_pos l]
 refine mem_image.mpr ⟨y,lo,?_⟩
 cases t
 simp_all
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
