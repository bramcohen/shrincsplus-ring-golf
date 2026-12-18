import Uniform2754OrdinaryHistoryWitness
import Uniform2754OrdinaryHistoryEarly
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 16500
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}
  {r : H → Choice} {b : H → Run} {a : H → Path} {m : Paired.Mask} {d : Fin 4}

omit [Fintype H] in
theorem leaveUnused {A : Finset H} {o : Plan H} {D : Fin 4 → Prop} {ds : List (Fin 4)}
    (h : requests 28 q z D ds A o) : ∀ j ∈ A,o j=none := by
  induction ds generalizing A o with
  | nil => rw [requests] at h; simp [h]
  | cons k ds ih =>
    rw [requests] at h
    split at h
    · obtain ⟨V,t,o',dis,_,next,rfl⟩ := h
      intro j hj
      dsimp only
      rw [if_neg (fun m => disjoint_left.mp dis hj m)]
      exact ih next j (mem_union_left _ hj)
    exact ih h

def suffix (m : Paired.Mask) (d : Fin 4) := m.filter fun i => d.val < i.val

omit [Fintype H] in
theorem padded {A : Finset H} {o : Plan H} (ds : List (Fin 4))
    (h : requests 28 q z (fun i => i ∈ m) (ds.filter fun i => d.val < i.val) A o) :
    requests 28 q z (fun i => i ∈ suffix m d) ds A o := by
  induction ds generalizing A o with
  | nil => exact h
  | cons k ds ih =>
    rw [List.filter_cons] at h
    rw [requests]
    by_cases late : d.val < k.val
    · simp only [late,decide_true,if_true,requests] at h
      have ek : k ∈ suffix m d ↔ k ∈ m := by simp only [suffix,mem_filter,late,and_true]
      simp only [ek]
      by_cases miss : k ∈ m
      · rw [if_pos miss] at h ⊢
        obtain ⟨V,t,b,dis,p,h',e⟩ := h
        exact ⟨V,t,b,dis,p,ih h',e⟩
      rw [if_neg miss] at h ⊢
      exact ih h
    simp [late] at h
    rw [if_neg (show k ∉ suffix m d by simp only [suffix,mem_filter,late,and_false,not_false_eq_true])]
    exact ih h

def block (V : Finset H) (r : H → Choice) : H → Choice :=
  fun i => if i ∈ V then .plain (.visit 0) else r i

def remaining (q z : ℕ) (d : Fin 4) (m : Paired.Mask) (r : H → Choice) (b : H → Run)
    (V : Finset H) := Early.start q z (block V r) b (suffix m d)

theorem clear {V : Finset H} {f : Plan H × ℚ}
    (h : f ∈ (remaining q z d m r b V).choices) {j : H} {t : Wide.Ticket}
    (e : f.1 j=some t) : j ∉ V ∧ r j=.plain .dark ∧ b j=.dark := by
  obtain ⟨s,y⟩ := (remaining q z d m r b V).dark f h j t e
  unfold block at s
  split at s
  · contradiction
  exact ⟨by assumption,s,y⟩

theorem collect (e : Test d w a (fun j => j ∈ m)) (hq : Fintype.card H ≤ q)
    (v : Wave.valid q z) (V : Finset H)
    (marked : ∀ j ∈ V,∃ l ≤ 8,∃ x,x < Geometry.size l ∧ markAt (a j) w (28+d.val) l x)
    (hx : ∀ j,Choice.Matches (a j) w 28 (r j))
    (hy : ∀ j,Models (a j) w 32 (b j)) :
    ∃ o : Plan H, (∀ j t,o j=some t → t.keeps 28 (a j) w) ∧
      1 ≤ ∑ f ∈ (remaining q z d m r b V).choices, if subplan f.1 o then f.2 else 0 := by
  let ds : List (Fin 4) := [0,1,2,3]
  have sorted : ds.Pairwise (fun i j => i.val < j.val) := by decide
  obtain ⟨o,h,me⟩ := afterSelection e hq v (ds.filter fun i => d.val < i.val)
    (sorted.filter _) (fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2) V marked
  refine ⟨o,fun j t ht => (me j t ht).2,?_⟩
  unfold remaining Early.start
  split
  · rename_i plain
    apply Early.Menu7.cover _ _ o (padded ds h)
    intro j t ht
    have unblocked : j ∉ V := fun hj => by
      have := leaveUnused h j (mem_union_right _ hj)
      rw [ht] at this
      contradiction
    obtain ⟨dark,h'⟩ := me j t ht
    refine ⟨(plain j).trans (congrArg Choice.plain ?_),quietNext (hy j) h'⟩
    rw [block,if_neg unblocked]
    by_contra ne
    obtain ⟨_,x,y⟩ := Run.span (hx j).1.1 ne
    exact Run.definite (hx j).1.1 le_rfl x (((hx j).1.2 _ (x.trans_le y)).symm.trans
      (dark.2 _ (x.trans_le y)))
  simp [Early.grant7,subplan]
#print axioms collect
#print axioms clear
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
