import Uniform2754ChainRepairPhysicalMerged
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

variable {X : Type} [DecidableEq X] {p : X → Path} {w : Path} {A B V : Finset X}
    {i j t : ℕ} {y : Site} {M : ℚ}

private theorem interior {x : ℤ} (l : 1 ≤ j) (h : j ≤ 7)
    (u : x ∈ options 8 (j+1) (width j)) :
    1 ≤ x ∧ x < 1+(innerSpan (j+1):ℤ) := by
  obtain ⟨e,c⟩ := mem_filter.mp u
  obtain ⟨a,b⟩ := mem_Icc.mp e
  interval_cases j <;> norm_num [innerSpan,width,Wave.amount,Geometry.size] at b c ⊢ <;> omega

theorem discounted (u : PairGroup p w A B i j M)
    (stop : t≤44) (av : V ⊆ A ∪ B) (dest : ∀ a ∈ V,(p a).site t=y)
    (age : i+1+12≤t) :
    Sparse p blank V t (tariff i j M true / 3) := by
  have l := u.low
  have h := u.high
  have cap := paired (j:=j+1) u.edge u.inner (by omega) (by omega) stop av dest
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
  have eq : tariff i j M true / 3 = M*twoFee (j+1) (t-(i+1)) := by
    rw [tariff,if_neg (by omega : j≠0),if_pos rfl,returned,min_eq_left (by omega : 10≤44-(i+1)),
      twoFee,if_pos (by omega : 12≤t-(i+1)),pow_succ]
    ring
  rw [eq]
  exact cap edge inner

theorem discountedZero (u : Club p w A i 0 M)
    (stop : t≤44) (av : V ⊆ A) (dest : ∀ a ∈ V,(p a).site t=y)
    (age : i+1+12≤t) :
    Sparse p blank V t (tariff i 0 M true / 3) := by
  have e := outerPrice (j:=0) (lag:=11) (by omega) stop u.hit u.one av dest (by omega) (by omega)
  refine sparseMono p e (Subset.refl _) ?_
  rw [tariff,if_pos rfl,if_pos rfl,reused,lag,min_eq_left (by omega : 9≤44-(i+1))]
  norm_num
  linarith [u.low]

#print axioms discounted
#print axioms discountedZero
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
