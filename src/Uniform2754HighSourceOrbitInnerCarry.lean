import Uniform2754HighSourceOrbitInnerSelect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
open Finset Contacts Cover PhysicalRanks Paired Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H] {a : H → Path} {w : Path}
    {R : Ranks H} {s q z J : ℕ} {d : Fin 4}

theorem outerBound (h : J ≤ 8) (i : H) (e : reserved (a i) w s d) :
    scoreAt a w s d J i ≤ 2^(d.val+1)-2^(9-J) := by
  by_cases pos : 0 < scoreAt a w s d J i
  · unfold scoreAt at pos ⊢
    obtain ⟨j,b,x,m,l,u,t⟩ := Wave.chosen pos
    have p := size_pos j
    have c := reservedClash e (k:=j) (y:=x) m (by omega) (by omega)
    rw [u]
    exact Nat.sub_le_sub_right ((Wave.widthLimit _ _ _ _ l).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))) _
  omega
theorem trimReserved (h : J ≤ 8) {A : Finset H} {n : ℕ}
    (old : ∀ i ∈ A,reserved (a i) w s d)
    (low : n ≤ ∑ i,scoreAt a w s d J i) :
    ∃ V,Disjoint A V ∧ Wave.Selection (fun i => if i ∈ A then 0 else scoreAt a w s d J i)
      (n-A.card*(2^(d.val+1)-2^(9-J))) V := by
  let f := scoreAt a w s d J
  let g := fun i => if i ∈ A then 0 else f i
  let k := n-A.card*(2^(d.val+1)-2^(9-J))
  have l : k ≤ ∑ i,g i := by
    have u : ∑ i ∈ A,f i ≤ A.card*(2^(d.val+1)-2^(9-J)) := by
      simpa using (sum_le_sum (s:=A) fun i hi => outerBound h i (old i hi))
    have p : ∑ i,f i = (∑ i ∈ A,f i) + ∑ i,g i := by
      have eq := sum_filter_add_sum_filter_not univ (fun i => i ∈ A) f
      simpa [sum_filter,g] using eq.symm
    change n ≤ ∑ i,f i at low
    unfold k;omega
  obtain ⟨V,hv⟩ := Wave.select l
  refine ⟨V,disjoint_left.mpr ?_,hv⟩
  intro i hi hv1
  have z := hv.trim i hv1
  have gg : g i=0 := if_pos hi
  rw [gg,add_zero] at z
  exact (not_lt.mpr hv.paid) z
theorem reservePart (hs : s+4 ≤ 36) (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (e : Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)))
    (free : ¬covered w a R (s+d.val))
    (A : Finset H) (paid : ∀ i ∈ A,reserved (a i) w s d) :
    ∃ V t,Disjoint A V ∧ Part s q z d A.card V t ∧
      ∀ i ∈ V,(t i).keeps s (a i) w := by
  let J := depth s d A.card
  have h : J ≤ 8 := by unfold J depth;split <;> omega
  obtain ⟨V,dis,pay⟩ := trimReserved h paid (need hs hq v e free J)
  let g := fun i => if i ∈ A then 0 else scoreAt a w s d J i
  have eq (i) (hi : i ∈ V) : g i = scoreAt a w s d J i :=
    if_neg (fun ha => disjoint_left.mp dis ha hi)
  have pos (i) (hi : i ∈ V) : 0 < scoreAt a w s d J i := by
    have l : invoice q z s d A.card ≤ ∑ j ∈ V,g j := pay.paid
    have u : (∑ j ∈ V,g j) < invoice q z s d A.card+g i := pay.trim i hi
    rw [eq i hi] at u;omega
  choose! t ht using fun i hi => selectOne h (pos i hi)
  have sm : ∑ j ∈ V,(t j).credit J = ∑ j ∈ V,g j :=
    sum_congr rfl fun j hj => (ht j hj).2.2.2.1.trans (eq j hj).symm
  refine ⟨V,t,dis,⟨le_trans pay.paid sm.ge,?_⟩,fun i hi => (ht i hi).2.2.2.2⟩
  intro i hi
  obtain ⟨a,b,c,l,_⟩ := ht i hi
  refine ⟨a,b,c,?_⟩
  change (∑ j ∈ V,(t j).credit J) < invoice q z s d A.card+(t i).credit J
  rw [sm,l,←eq i hi]
  exact pay.trim i hi

/-- Selected inner witnesses retain the required exclusion against every later slot. -/
theorem reservedLater {e : Fin 4} {i : H} (u : d.val < e.val)
    (p : 0 < inside a w s d i) : reserved (a i) w s e := by
  unfold inside at p
  obtain ⟨j,h,x,m,_,v⟩ := Wave.InnerQuota.point p
  change markAt (a i) w (s+d.val) j x at m
  rcases v with v|⟨rfl,rfl⟩
  · exact Or.inl (Or.inr ⟨d,u,j,by omega,x,v,m⟩)
  exact Or.inr ⟨d,u,m⟩

theorem monotone {e : Fin 4} {i : H} (u : d.val < e.val)
    (old : reserved (a i) w s d) : reserved (a i) w s e := by
  rcases old with (n|⟨c,m,t⟩)|⟨c,m,t⟩
  · exact Or.inl (Or.inl n)
  · exact Or.inl (Or.inr ⟨c,lt_trans m u,t⟩)
  exact Or.inr ⟨c,lt_trans m u,t⟩
#print axioms reservePart
#print axioms reservedLater
#print axioms monotone
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
