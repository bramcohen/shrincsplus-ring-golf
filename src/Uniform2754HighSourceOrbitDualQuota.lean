import Uniform2754HighSourceOrbitInnerCarry
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
open Finset Contacts Cover PhysicalRanks Paired Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
variable {I : Type} [Fintype I] [DecidableEq I] {a : I → Path} {w : Path}
  {R : Ranks I} {s q z : ℕ} {d : Fin 4}

def Funds (a : I → Path) (w : Path) (s q z : ℕ) (d : Fin 4) (A V : Finset I)
    (t : I → Ticket) (next : Finset I → ℚ) (price : ℚ) :=
  (∃ widths, Policy (fun i => (t i).credit (depth s d A.card)) price
    widths V (goal q z s d A.card) q (fun S => next (A ∪ S))) ∨
  (d.val ≤ 2 ∧ (∀ i,(event (a i) w (s+d.val+1)).arrival ≠ true) ∧
    ∃ i∈V,markAt (a i) w (s+d.val) 0 0 ∧
      ∀ U,Disjoint A U → i∉U →
      trimmed U (inside a w s d) (quarterGoal q z s d A.card) →
      (∀ j∈U,0 < inside a w s d j) →
      ∃ widths,Policy (inside a w s d) price widths U (quarterGoal q z s d A.card) q
        (fun S => next (insert i (A ∪ S))))

theorem finish {V : Finset I} {next : Finset I → ℚ} {price : ℚ}
    (p : Pays V next price) (future : ∀ S ⊆ V,1 ≤ next S) : 1 ≤ price := by
  obtain ⟨m,nn,full,bill⟩ := p
  refine full.trans (le_trans (sum_le_sum ?_) bill)
  intro S h
  have sub := mem_powerset.mp h
  exact le_mul_of_one_le_right (nn S sub) (future S sub)

theorem dual (hs : s+4 ≤ 36) (hq : Fintype.card I ≤ q) (v : Wave.valid q z)
    (e : ∀ d : Fin 4, Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)) ∨
      covered w a R (s+d.val))
    (cost : List (Fin 4) → Finset I → ℚ)
    (endCost : ∀ A,1 ≤ cost [] A)
    (skip : ∀ d ds A,covered w a R (s+d.val) → cost ds A ≤ cost (d::ds) A)
    (charge : ∀ d ds A,busy a w s ⊆ A → (∀ j∈A,reserved (a j) w s d) →
      deficit a w R s d → ∀ V t,Disjoint A V → Part s q z d A.card V t →
      (∀ j ∈ V,(t j).keeps s (a j) w) → Funds a w s q z d A V t (cost ds) (cost (d::ds) A))
    (ds : List (Fin 4)) (sort : ds.Pairwise (fun i j => i.val < j.val)) (A : Finset I)
    (inc : busy a w s ⊆ A) (old : ∀ d∈ds,∀ j∈A,reserved (a j) w s d) :
    1 ≤ cost ds A := by
  induction ds generalizing A with
  | nil => exact endCost A
  | cons d ds ih =>
    obtain ⟨prior,rest⟩ := List.pairwise_cons.mp sort
    have prev (b : Fin 4) (h : b∈ds) := old b (List.mem_cons_of_mem _ h)
    by_cases h : covered w a R (s+d.val)
    · exact (ih rest A inc prev).trans (skip d ds A h)
    have ex := old d List.mem_cons_self
    obtain ⟨V,t,dis,part,keep⟩ := reservePart hs hq v ((e d).resolve_right h) h A ex
    have carry (b : Fin 4) (m : b∈ds) (j : I) (hj : j∈V) : reserved (a j) w s b := by
      apply Or.inl
      apply earlier (t:=t j) _ (keep j hj)
      rw [(part.2 j hj).1]
      exact prior _ m
    rcases charge d ds A inc ex h V t dis part keep with ⟨_,plan⟩|⟨small,quiet,i,hi,m,offer⟩
    · refine finish (replay plan (fromPart part) ((card_le_univ V).trans hq)) ?_
      intro S sub
      refine ih rest _ (inc.trans subset_union_left) ?_
      intro b hb j hj
      exact (mem_union.mp hj).elim (prev b hb j) (fun g => carry b hb j (sub g))
    obtain ⟨U,sep,ne,trim,pos⟩ := quarter hs hq v ((e d).resolve_right h) h small quiet A ex m
    obtain ⟨_,plan⟩ := offer U sep ne trim pos
    refine finish (replay plan trim ((card_le_univ U).trans hq)) ?_
    intro S sub
    refine ih rest _ (inc.trans (subset_union_left.trans (subset_insert _ _))) ?_
    intro b hb j hj
    rcases mem_insert.mp hj with rfl|g
    · exact carry b hb _ hi
    rcases mem_union.mp g with was|added
    · exact prev _ hb j was
    exact reservedLater (prior _ hb) (pos j (sub added))
#print axioms dual
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
