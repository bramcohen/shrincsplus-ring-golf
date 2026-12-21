import Uniform2754ChainLateProofTraceCounted

/-! A lane seen before reset but still uncounted must have been inactive
at reset. Bound their number by the rounded stale bucket. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}

def occupied (k : Fin 3) (x : Ticket) (y : Bucket n) (a : Schedule n j) (t : ℕ) :=
  retained k x y a t ∪ pending a t

def bucketLimit (n s : ℕ) :=
  let g := min 7 ((s+1)/2)
  if g = 7 then n else 2*g

theorem occupied_count (plan : admissibleStops k x y a r) (t : ℕ) :
    (occupied k x y a t).card = (retained k x y a t).card +
      (if 1 < (restart k x y a t).card then 2 else 0) := by
  have dis : Disjoint (retained k x y a t) (pending a t) := by
    rw [disjoint_left]
    exact fun i h m => (mem_filter.mp (pending_subset plan t m)).2.2 h
  rw [occupied,card_union_of_disjoint dis,pending_count plan]

theorem occupied_sub (l t : ℕ) : occupied k x y a t ⊆ counted k x y a l t := by
  intro i hi
  simp only [occupied,counted,mem_union] at *
  tauto

theorem uncounted_sub (plan : admissibleStops k x y a r) {l t : ℕ}
    (le : l ≤ t) (hi : t ≤ j) :
    counted k x y a 0 t \ counted k x y a l t ⊆
      counted k x y a 0 l \ occupied k x y a l := by
  intro i m
  obtain ⟨ever,out⟩ := mem_sdiff.mp m
  have no : i ∉ occupied k x y a t := fun h => out (occupied_sub l t h)
  have hist : i ∈ historySet (encode k x y a) 0 t := by
    simp only [counted,occupied,mem_union] at ever no
    tauto
  obtain ⟨d,hd,lt,seen⟩ := (mem_filter.mp hist).2
  have early : d.val < l := by
    by_contra! same
    exact out (mem_union.mpr (.inl (mem_union.mpr (.inl
      (mem_filter.mpr ⟨mem_univ _,d,same,lt,seen⟩)))))
  refine mem_sdiff.mpr ⟨mem_union.mpr (.inl (mem_union.mpr (.inl
    (mem_filter.mpr ⟨mem_univ _,d,hd,early,seen⟩)))),?_⟩
  intro occ
  apply out
  by_cases e : l = t
  · subst t
    exact occupied_sub l l occ
  have hit : i ∈ retained k x y a l ∪ restart k x y a l :=
    mem_union.mpr ((mem_union.mp occ).imp_right (fun h => pending_subset plan l h))
  exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr
    ⟨mem_univ _,⟨l,by omega⟩,le_rfl,by simpa using (lt_of_le_of_ne le e),hit⟩))))

theorem stale_bound (plan : admissibleStops k x y a r) {l t : ℕ}
    (le : l ≤ t) (hi : t ≤ j) :
    (counted k x y a 0 t \ counted k x y a l t).card ≤
      bucketLimit n ((counted k x y a 0 l).card - (occupied k x y a l).card) := by
  have sub := card_le_card (uncounted_sub plan le hi)
  rw [card_sdiff_of_subset (occupied_sub 0 l)] at sub
  unfold bucketLimit
  dsimp only
  split
  · simpa using card_le_univ (counted k x y a 0 t \ counted k x y a l t)
  · omega

#print axioms occupied_count
#print axioms stale_bound
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
