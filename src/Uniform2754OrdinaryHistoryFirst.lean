import Uniform2754OrdinaryHistoryPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 13500
variable {H : Type} [Fintype H] [DecidableEq H] {a : H → Path} {w : Path}
    {q z : ℕ} {d : Fin 4} {r : H → Choice} {b : H → Run}

/-- The initial miss is joined and unvisited. Its outer area is due even
    though the rank comparison itself lies in the partial prefix word. -/
def possible (a : H → Path) (w : Path) (d : Fin 4) :=
  ∃ R c y, beyond 7 d w a R c y

theorem quota (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (e : possible a w d) :
    ∃ V t, Disjoint (busy a w 28) V ∧
      Part 28 q z d (busy a w 28).card V t ∧
      ∀ j ∈ V, (t j).keeps 28 (a j) w := by
  obtain ⟨R,c,y,e⟩ := e
  let p := fun j => completePath (a j) (c j)
  let u := completePath w y
  let A := busy p u 28
  let J := depth 28 d A.card
  have h : J ≤ 8 := by unfold J depth;split <;> omega
  have eq : A = busy a w 28 := busyEq a w c y (by decide)
  have paid : ∀ i ∈ A,exposed (p i) u 28 d := fun _ hi => Or.inl (mem_filter.mp hi).2
  have joined : Joined (paths p) (46-(28+d.val+1)) (28+d.val+1) (Sibling u (28+d.val)) := by
    rw [show 46-(28+d.val+1)=45-(28+d.val) by omega]
    exact e.1
  have need : demand q z 28 d J ≤ ∑ i,scoreAt p u 28 d J i := by
    rw [demand,if_pos (by omega)]
    exact Wave.longBound (f:=frame u (28+d.val)) joined e.2.1 (by omega) hq v J
  obtain ⟨V,dis,pay⟩ := trimOverlap h paid need
  let f := fun i => if i ∈ A then 0 else scoreAt p u 28 d J i
  have ef (i) (hi : i ∈ V) : f i = scoreAt p u 28 d J i :=
    if_neg (fun ha => disjoint_left.mp dis ha hi)
  have pos (i) (hi : i ∈ V) : 0 < scoreAt p u 28 d J i := by
    have l : invoice q z 28 d A.card ≤ ∑ j ∈ V,f j := pay.paid
    have g : (∑ j ∈ V,f j) < invoice q z 28 d A.card+f i := pay.trim i hi
    rw [ef i hi] at g;omega
  choose! t ht using fun i hi => selectOne h (pos i hi)
  have sm : ∑ j ∈ V,(t j).credit J = ∑ j ∈ V,f j :=
    sum_congr rfl fun j hj => (ht j hj).2.2.2.1.trans (ef j hj).symm
  rw [←eq]
  refine ⟨V,t,dis,⟨le_trans pay.paid sm.ge,?_⟩,fun i hi =>
    ((t i).original _ _ (c i) y (by decide : 28+4 ≤ 36)).mp (ht i hi).2.2.2.2⟩
  intro i hi
  obtain ⟨l,m,n,k,_⟩ := ht i hi
  refine ⟨l,m,n,?_⟩
  change (∑ j ∈ V,(t j).credit J) < invoice q z 28 d A.card+(t i).credit J
  rw [sm,k,←ef i hi]
  exact pay.trim i hi

def bothDark (r : H → Choice) (b : H → Run) : H → Run :=
  fun j => if r j = .plain .dark then b j else .visit 0
def current (r : H → Choice) := fun j => (r j).run
def initial (q z : ℕ) (d : Fin 4) (r : H → Choice) (b : H → Run) :=
  let n := used (current r)
  if (∀ j,r j = .plain ((r j).run)) ∧ 0 < invoice q z 28 d n then
    offers (depth 28 d n) (invoice q z 28 d n) (bothDark r b) d
  else {((fun _ => none : Plan H),(1:ℚ))}

theorem safe {e : Plan H × ℚ} (he : e ∈ initial q z d r b) :
    0 ≤ e.2 ∧ ∀ j t,e.1 j=some t → r j=.plain .dark ∧ b j=.dark := by
  unfold initial at he
  dsimp only at he
  split at he
  · obtain ⟨j,hj,ha⟩ := mem_biUnion.mp he
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),?_⟩
    intro i t hi
    simp only [takeOne] at hi
    split at hi
    · rename_i h
      subst i
      have v := (mem_filter.mp hj).2
      unfold bothDark at v
      split at v
      · exact ⟨by assumption,v⟩
      contradiction
    contradiction
  rw [mem_singleton] at he
  subst e
  simp

theorem firstCover (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (e : possible a w d) (m : ∀ j,Choice.Matches (a j) w 28 (r j))
    (l : ∀ j,Models (a j) w 32 (b j)) :
    ∃ o : Plan H, (∀ j t,o j=some t → t.keeps 28 (a j) w) ∧
      1 ≤ ∑ f ∈ initial q z d r b, if subplan f.1 o then f.2 else 0 := by
  unfold initial
  dsimp only
  split
  · rename_i ok
    have eq : busy a w 28 = univ.filter fun j => current r j ≠ .dark := by
      ext j
      rw [busy,mem_filter,mem_filter]
      simp only [mem_univ,true_and,ne_eq,current]
      apply not_congr
      refine ⟨fun h => ?_,fun h => h ▸ (m j).1⟩
      by_contra ne
      obtain ⟨_,x,y⟩ := Run.span (m j).1.1 ne
      exact Run.definite (m j).1.1 le_rfl x (((m j).1.2 _ (x.trans_le y)).symm.trans
        (h.2 _ (x.trans_le y)))
    obtain ⟨V,t,dis,part,keep⟩ := quota hq v e
    rw [eq] at dis part
    let o : Plan H := fun j => if j ∈ V then some (t j) else none
    refine ⟨o,?_,fraction _ _ ok.2 part.1 ?_ (fun j hj => if_pos hj)⟩
    · intro j u hj
      unfold o at hj
      split at hj
      · rename_i hu;cases hj;exact keep _ hu
      contradiction
    intro j hj
    have dark : (r j).run = .dark := by
      by_contra ne
      exact disjoint_left.mp dis (mem_filter.mpr ⟨mem_univ _,ne⟩) hj
    have hd : bothDark r b j = .dark := by
      rw [bothDark,if_pos ((ok.1 j).trans (congrArg Choice.plain dark))]
      exact quietNext (l j) (keep j hj)
    obtain ⟨i,u,c,_⟩ := part.2 j hj
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hd⟩,
      mem_image.mpr ⟨t j,listed _ _ _ i u c,rfl⟩⟩
  exact ⟨fun _ => none,by simp,by simp [subplan]⟩

#print axioms firstCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
