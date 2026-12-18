import Uniform2754ChainRepairBand
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

variable {X : Type} [DecidableEq X] {p : X → Path} {w : Path} {A B V : Finset X}
    {i j t : ℕ} {y : Site} {M : ℚ}

/-- Uniform joint price of a whole positive-width class at one prescribed later site. -/
def returned (i j : ℕ) : ℚ := 3 * 2^j / (2:ℚ)^(min 10 (44-(i+1)))

structure PairGroup (p : X → Path) (w : Path) (A B : Finset X) (i j : ℕ) (M : ℚ) : Prop where
  low : 1 ≤ j
  high : j ≤ 7
  edge : Club p w A i j M
  inner : Club p w B i (j+1) M
  exactEdge : ∀ a ∈ A, inGroup (p a) w i 8 j (width j)
  exactInner : ∀ a ∈ B, inGroup (p a) w i 8 (j+1) (width j)

theorem PairGroup.unused (u : PairGroup p w A B i j M) :
    ((A ∪ B).card:ℚ) ≤ (1+2^j) * M := by
  have e := u.edge.total (D:=options 8 j (width j)) u.exactEdge
  have f := u.inner.total (D:=options 8 (j+1) (width j)) u.exactInner
  refine (Nat.cast_le.mpr (card_union_le A B)).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add e f).trans ?_
  rw [←add_mul,←Nat.cast_add,freshCount u.low u.high,Nat.cast_add,Nat.cast_one,Nat.cast_pow,
    Nat.cast_ofNat]

private theorem interior {x : ℤ} (l : 1 ≤ j) (h : j ≤ 7)
    (u : x ∈ options 8 (j+1) (width j)) :
    1 ≤ x ∧ x < 1+(innerSpan (j+1):ℤ) := by
  obtain ⟨e,c⟩ := mem_filter.mp u
  obtain ⟨a,b⟩ := mem_Icc.mp e
  interval_cases j <;> norm_num [innerSpan,width,Wave.amount,Geometry.size] at b c ⊢ <;> omega

theorem PairGroup.reuse (u : PairGroup p w A B i j M)
    (stop : t≤44) (av : V ⊆ A ∪ B)
    (dest : ∀ a ∈ V,(p a).site t=y)
    (ret : ∀ a ∈ V,laterSite (p a) w i t ∨ t=44) :
    Sparse p blank V t (M*returned i j) := by
  have l := u.low
  have h := u.high
  by_cases early : i+1≤34
  · have r (a) (ha : a∈V) : laterSite (p a) w i t := by
      rcases ret a ha with r|r
      · exact r
      exact Or.inr (Or.inr ⟨r,by omega⟩)
    have paired := freshPair (j:=j+1) u.edge u.inner (by omega) stop av dest r
    have edge (a) (ha : a ∈ V ∩ A) :
        ∃ x,markAt (p a) w i (j+1-1) x ∧ 0 ≤ x ∧ x < (0:ℤ)+(edgeSpan (j+1):ℤ) := by
      obtain ⟨x,lx,hx,e⟩ := inGroup.hit (u.exactEdge a (mem_inter.mp ha).2)
      have := size_pos j
      refine ⟨x,⟨lx,by change x ≤ Geometry.size j; omega,e⟩,lx,?_⟩
      interval_cases j <;> norm_num [edgeSpan,Geometry.size] at hx ⊢ <;> omega
    have inner (a) (ha : a ∈ V ∩ B) :
        ∃ x,markAt (p a) w i (j+1) x ∧ 1 ≤ x ∧ x < (1:ℤ)+(innerSpan (j+1):ℤ) := by
      obtain ⟨x,m,e⟩ := u.exactInner a (mem_inter.mp ha).2
      obtain ⟨lx,hx⟩ := mem_Icc.mp (mem_filter.mp m).1
      have := size_pos (j+1)
      refine ⟨x,⟨lx,by omega,?_⟩,interior l h m⟩
      change (frame w i).atSite (j+1) ((p a).site (i+1+(j+1))) (1024+x)
      rw [e];exact atTarget ..
    refine sparseMono p (paired edge inner) (Subset.refl _) (mul_le_mul_of_nonneg_left ?_ u.edge.low)
    rw [returned,min_eq_left (by omega : 10≤44-(i+1)),twoFee,pow_succ]
    split <;> linarith [show (0:ℚ) ≤ 2^j by positivity]
  rcases V.eq_empty_or_nonempty with z|⟨a,ha⟩
  · intro T sub _
    have e : T=∅ := eq_empty_of_forall_notMem (fun x hx => by have := sub hx; simp [z] at this)
    rw [e,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg u.edge.low (by unfold returned;positivity)
  have age : i+1+lag i ≤ t := by
    rcases ret a ha with r|r
    · rcases mem_union.mp (av ha) with e|e
      · obtain ⟨_,m,s⟩ := u.edge.mark e
        have := delay m s u.edge.width r
        unfold lag;omega
      obtain ⟨_,m,s⟩ := u.inner.mark e
      have := delay m s u.inner.width r
      unfold lag;omega
    have := u.edge.first
    unfold lag;omega
  have e := u.edge.returnSite (T:=V ∩ A) inter_subset_right
    (fun a ha => dest a (mem_inter.mp ha).1) stop age
  have f := u.inner.returnSite (T:=V ∩ B) inter_subset_right
    (fun a ha => dest a (mem_inter.mp ha).1) stop age
  have sub : V ⊆ V ∩ A ∪ V ∩ B := by
    rw [←inter_union_distrib_left];exact subset_inter (Subset.refl _) av
  refine sparseMono p (sumSite sub e f) (Subset.refl _) ?_
  rw [reused,reused,returned,lag,min_eq_right (by omega : 44-(i+1)≤9),
    min_eq_right (by omega : 44-(i+1)≤10),pow_succ]
  exact le_of_eq (by ring)
#print axioms PairGroup.unused
#print axioms PairGroup.reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair

