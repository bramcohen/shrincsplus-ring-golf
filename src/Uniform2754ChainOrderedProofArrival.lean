import Uniform2754ChainOrderedProofGuard
import Uniform2754ChainOrderedProofSeparate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)


theorem sourceGap {u s : Site} (b : Bool) (hs : s=Reentry.source u b) :
    Geometry.same ((s.val:ℤ)-u.val) 1024 ∨ Geometry.same ((s.val:ℤ)-u.val) (-1024) := by
  subst s
  cases b <;> simp [Reentry.source,Geometry.same] <;> omega

theorem arrived {r t : ℕ} {d : ℤ} (X : Bucket n) (a : Fin n) (b : Bool)
    (p : (Event.path k (X a)).site t=Reentry.source ((Event.path k x).site t) b)
    (ord : r ≤ t) (init : Geometry.same d
      (((Event.path k (X a)).site r).val-((Event.path k x).site r).val : ℤ))
    (lo : -4 ≤ d) (hi : d ≤ 4) :
    8 ≤ t-r ∧ (d.natAbs ≤ 2 → 9 ≤ t-r) ∧ (d.natAbs ≤ 1 → 10 ≤ t-r) := by
  have g := physicalGap (Event.tapes k X) (Event.path k x) r (t-r) a init
  rw [Nat.add_sub_of_le ord] at g
  obtain ⟨u,v,ul,uh,vl,vh,G⟩ := g
  have forbid (young : (-1 ≤ d ∧ d ≤ 1 ∧ t-r ≤ 9) ∨ (-2 ≤ d ∧ d ≤ 2 ∧ t-r ≤ 8) ∨
       (-4 ≤ d ∧ d ≤ 4 ∧ t-r ≤ 7)) : False := by
    obtain ⟨one,two,_⟩ := ordinaryAge ul uh vl vh young
    rcases sourceGap b p with h|h
    · exact one (Eq.trans G h)
    exact two (Eq.trans G h)
  refine ⟨Classical.byContradiction fun g => forbid (.inr (.inr ⟨lo,hi,by omega⟩)),?_,?_⟩
  · intro t
    by_contra u
    exact forbid (.inr (.inl ⟨by omega,by omega,by omega⟩))
  intro t
  by_contra u
  exact forbid (.inl ⟨by omega,by omega,by omega⟩)

theorem markedSource (a : Fin n) (m : a ∈ v.R) (X : Bucket n) (hx : v.H a (X a))
    (t : ℕ) (b : Bool) (time : j < t)
    (p : (Event.path k (X a)).site t=Reentry.source ((Event.path k x).site t) b) :
    bill v a t ≤ v.base a/2048 := by
  obtain ⟨_,top,lo,hi⟩ := v.valid a m
  have f := v.site a m _ hx
  simp only [releaseFrame,FrameOf.atSite,Geometry.same,Geometry.orient,size,pow_zero,one_mul] at f
  have age : 8 ≤ t-v.r a ∧ ((v.d a).natAbs ≤ 2 → 9 ≤ t-v.r a) ∧
      ((v.d a).natAbs ≤ 1 → 10 ≤ t-v.r a) := by
    split at f
    · simpa using arrived X a b p (r:=v.r a) (d:= -v.d a) (by omega)
        (by unfold Geometry.same;omega) (by omega) (by omega)
    exact arrived X a b p (r:=v.r a) (by omega) f.symm lo hi
  have fee : 2^(11-(t-v.r a)) ≤ dated (j+1) (v.r a) (v.d a) := by
    refine le_min ?_ (Nat.pow_le_pow_right (by decide) (by omega))
    have up (q : ℕ) (h : 11-(t-v.r a) ≤ q) := Nat.pow_le_pow_right (by decide : 0<2) h
    unfold priorFee baseFee
    dsimp
    split
    · exact (up 0 (by omega)).trans (by split_ifs <;> decide)
    split
    · exact (up 1 (by have := age.2.2 (by omega);omega)).trans (by decide)
    split
    · exact (up 2 (by have := age.2.1 (by omega);omega)).trans (by decide)
    exact (up 3 (by omega)).trans (by decide)
  have nc := disjoint_right.mp v.separate (mem_union_left v.U m)
  have nu := disjoint_right.mp v.disjoint m
  simp only [bill,begins,if_pos m,Population.base,datedRate,if_neg nc,if_neg nu]
  exact div_le_div_of_nonneg_right (by exact_mod_cast fee) (by norm_num)
#print axioms markedSource
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
