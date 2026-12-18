import Uniform2754HighSourceOrbitInnerExtend
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
open Finset Contacts Cover PhysicalRanks Paired Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
variable {I : Type} [Fintype I] [DecidableEq I] {a : I → Path} {w : Path}
    {R : Ranks I} {s q z : ℕ} {d : Fin 4}

def quarterGoal (q z s : ℕ) (d : Fin 4) (n : ℕ) :=
  256-Wave.residual q z (s+d.val+1) 10 256-4*q-n*(if d.val=2 then 4 else 0)

theorem quarter (hs : s+4 ≤ 36) (hq : Fintype.card I ≤ q) (v : Wave.valid q z)
    (e : Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)))
    (free : ¬covered w a R (s+d.val))
    (small : d.val ≤ 2)
    (quiet : ∀ i,(event (a i) w (s+d.val+1)).arrival ≠ true)
    (A : Finset I) (paid : ∀ i ∈ A,reserved (a i) w s d)
    {owner : I} (first : markAt (a owner) w (s+d.val) 0 0) :
    ∃ V,Disjoint A V ∧ owner∉V ∧
      trimmed V (inside a w s d) (quarterGoal q z s d A.card) ∧
      ∀ i∈V,0 < inside a w s d i := by
  let F := inside a w s d
  let g := fun i => if i ∈ A then 0 else F i
  rw [show 45-(s+d.val)=46-(s+d.val+1) by omega] at e
  have unvisited : ¬Visited (paths a) (s+d.val+1) (Sibling w (s+d.val)) := fun h => free (Or.inl h)
  have low := Wave.InnerQuota.demand (f:=frame w (s+d.val)) e unvisited (by omega) hq v
  have l : quarterGoal q z s d A.card ≤ ∑ i,g i := by
    have u : ∑ i ∈ A,F i ≤ A.card*(if d.val=2 then 4 else 0) := by
      simpa using (sum_le_sum (s:=A) fun i hi => reservedCost (p:=a) small (paid i hi) (quiet i))
    have p : ∑ i,F i = (∑ i ∈ A,F i) + ∑ i,g i := by
      have eq := sum_filter_add_sum_filter_not univ (fun i => i ∈ A) F
      simpa [sum_filter,g] using eq.symm
    change 256-Wave.residual q z (s+d.val+1) 10 256-4*q ≤ ∑ i,F i at low
    unfold quarterGoal
    omega
  obtain ⟨V,sel⟩ := Wave.select l
  have pos (i : I) (h : i∈V) : 0 < g i := by
    have t := sel.trim i h
    have b := sel.paid
    omega
  have away (i : I) (h : i∈V) : i∉A := fun m => (ne_of_gt (pos i h)) (if_pos m)
  have eq (i : I) (h : i∈V) : g i=inside a w s d i := if_neg (away i h)
  have yes (i : I) (h : i∈V) : 0 < inside a w s d i := (eq i h) ▸ pos i h
  refine ⟨V,disjoint_left.mpr (fun _ ha hv => away _ hv ha),?_,?_,yes⟩
  · intro h
    exact (ne_of_gt (yes owner h)) (firstFree first)
  have m := sum_congr (Eq.refl V) eq
  unfold trimmed
  rw [←m]
  exact ⟨sel.paid,fun i hi => by rw [←eq i hi];exact sel.trim i hi⟩
#print axioms quarter
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
