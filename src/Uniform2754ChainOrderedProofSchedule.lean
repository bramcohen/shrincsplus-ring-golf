import Uniform2754ChainOrderedProofDue
import Alias29ContactsGuard
import Uniform2754ChainOrderedProofSeparate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)


theorem ageGuard {r : ℕ} (a : Fin n) (X : Bucket n) (bound : r ≤ 44)
    (start : ∃ d : ℤ, -4 ≤ d ∧ d ≤ 4 ∧ Geometry.same d
      (((Event.path k (X a)).site r).val-((Event.path k x).site r).val : ℤ))
    (hit : Touches ((Event.path k (X a)).site 44) ((Event.path k x).site 44))
    (ne : (Event.path k (X a)).site 44 ≠ (Event.path k x).site 44) : 7 ≤ 44-r := by
  by_contra! u
  obtain ⟨d,g,l,m⟩ := start
  have v := physicalGap (Event.tapes k X) (Event.path k x) r (44-r) a m
  rw [Nat.add_sub_of_le bound] at v
  obtain ⟨z,f,s,t,_⟩ := gapBound v g l
  have w := size_mono (show 44-r ≤ 6 by omega)
  change _ ≤ 64 at w
  have e := supportSeparated (touchSupport hit) f (by omega) (by omega)
  rw [e] at f
  apply ne
  apply Fin.ext
  change Geometry.same 0 (((Event.path k (X a)).site 44).val-((Event.path k x).site 44).val : ℤ) at f
  unfold Geometry.same at f
  omega

theorem beginsUpper (a : Fin n) : begins v a ≤ j+1 := by
  unfold begins
  split
  · exact (v.valid a ‹_›).2.1
  split <;> omega

theorem actualAge (a : Fin n) (X : Bucket n) (hx : v.H a (X a)) (hi : j ≤ 43)
    (hit : Touches ((Event.path k (X a)).site 44) ((Event.path k x).site 44))
    (ne : (Event.path k (X a)).site 44 ≠ (Event.path k x).site 44) : 7 ≤ 44-begins v a := by
  have t := beginsUpper v a
  rcases mem_union.mp (v.all a) with m|c
  · rcases mem_union.mp m with m|u
    · rw [begins,if_pos m]
      have b := v.valid a m
      apply ageGuard a X (by omega) _ hit ne
      have f := v.site a m _ hx
      simp only [releaseFrame,FrameOf.atSite,Geometry.same,Geometry.orient,size,pow_zero,one_mul] at f
      split at f
      · exact ⟨-v.d a,by omega,by omega,by unfold Geometry.same;omega⟩
      · exact ⟨v.d a,b.2.2.1,b.2.2.2,f.symm⟩
    have e := disjoint_left.mp v.disjoint u
    rw [begins,if_neg e,if_pos u]
    decide
  have e := disjoint_left.mp v.separate c
  rw [mem_union,not_or] at e
  rw [begins,if_neg e.1,if_neg e.2]
  apply ageGuard a X (by omega) _ hit ne
  exact ⟨0,by decide,by decide,by rw [v.center a c _ hx,sub_self];rfl⟩
end
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)


theorem newMarker (a : Fin n) (X : Bucket n) (hx : v.H a (X a))
    (i l : ℕ) (u : ℤ) (time : j < i) (lo : 32 ≤ j)
    (touch : (siblingFrame (Event.path k x) i).marker (Event.tapes k X) (i+1) l u a) :
    bill v a (i+1+l) ≤ v.base a/2048 := by
  by_cases m : a ∈ v.R
  · exact markedLater v a m X hx i l u time touch
  rcases mem_union.mp (v.all a) with z|z
  · have e := (mem_union.mp z).resolve_left m
    have nc := disjoint_right.mp v.separate z
    simp [bill,begins,m,e,Population.base,datedRate,nc,show 11-(i+1+l)=0 by omega]
  have nu : a ∉ v.U := fun hu => disjoint_left.mp v.separate z (mem_union_right _ hu)
  have site : (releaseFrame (Event.path k x) i (j+1)).atSite 0
      ((Event.tapes k X).pos a (j+1)) 0 := by
    change (releaseFrame (Event.path k x) i (j+1)).atSite 0 ((Event.path k (X a)).site (j+1)) 0
    rw [v.center a z _ hx]
    simp [releaseFrame,FrameOf.atSite,Geometry.same,Geometry.orient,size]
  obtain ⟨b,q,t,w⟩ := physicalRelease (by omega) site touch
  have age : 10 ≤ i+1-(j+1)+l := by
    by_contra! e
    have bad := (releaseAge (by decide) (by decide) (by omega) q t w).2.2 (by decide)
    omega
  simp only [bill,begins,if_neg m,if_neg nu,Population.base,datedRate,if_pos z]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have s : 11-(i+1+l-(j+1)) ≤ 1 := by omega
  exact (pow_le_pow_right₀ (show (1:ℚ)≤2 by norm_num) s).trans_eq (pow_one _)
end
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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
end
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

theorem sourceFresh (a : Fin n) (X : Bucket n) (hx : v.H a (X a))
    (t : ℕ) (b : Bool) (time : j < t) (lo : 32 ≤ j)
    (p : (Event.path k (X a)).site t=Reentry.source ((Event.path k x).site t) b) :
    bill v a t ≤ v.base a/2048 := by
  by_cases m : a ∈ v.R
  · exact markedSource v a m X hx t b time p
  rcases mem_union.mp (v.all a) with z|z
  · have e := (mem_union.mp z).resolve_left m
    have nc := disjoint_right.mp v.separate z
    simp [bill,begins,m,e,Population.base,datedRate,nc,show 11-t=0 by omega]
  have nu : a ∉ v.U := fun hu => disjoint_left.mp v.separate z (mem_union_right _ hu)
  have init : Geometry.same 0
      (((Event.path k (X a)).site (j+1)).val-((Event.path k x).site (j+1)).val : ℤ) := by
    rw [v.center a z _ hx,sub_self]
    rfl
  have age := (arrived X a b p (by omega) init (by decide) (by decide)).2.2 (by decide)
  simp only [bill,begins,if_neg m,if_neg nu,Population.base,datedRate,if_pos z]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have s : 11-(t-(j+1)) ≤ 1 := by omega
  exact (pow_le_pow_right₀ (show (1:ℚ)≤2 by norm_num) s).trans_eq (pow_one _)

theorem sourceCone {a w : Path} {t g : ℕ} {f : FrameOf} (base : f.atSite 0 (w.site t) 1)
    (b : Bool) (e : a.site (t+g)=Reentry.source (w.site (t+g)) b) :
    ∃ y : ℕ, 2^g ≤ y ∧ y ≤ 2^(g+1) ∧ f.atSite g (a.site (t+g)) (↑(1024+y:ℕ)) := by
  obtain ⟨u,v,m,p⟩ := cone base g
  have q := sourceGap b e
  unfold FrameOf.atSite Geometry.orient Geometry.same at p ⊢
  unfold Geometry.same at q
  split at p
  · rcases q with r|r
    · exact ⟨u+1,by omega,by omega,by split <;> first | omega | contradiction⟩
    · exact ⟨u,v,by omega,by split <;> first | omega | contradiction⟩
  · rcases q with r|r
    · exact ⟨u,v,by omega,by split <;> first | omega | contradiction⟩
    · exact ⟨u+1,by omega,by omega,by split <;> first | omega | contradiction⟩
end
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)


def guardUnits (r : ℕ) : ℚ := 2^(11-max 7 (44-r))
def ratePer (a : Fin n) : ℚ := max (v.base a) (guardUnits (begins v a)) / 2048

theorem guardUnitsCap (r : ℕ) :
    (r ≤ 33 → guardUnits r=1) ∧ (r ≤ 36 → guardUnits r ≤ 8) ∧ guardUnits r ≤ 16 := by
  unfold guardUnits
  refine ⟨fun h => ?_,fun h => ?_,?_⟩
  · rw [show 11-max 7 (44-r)=0 by omega,pow_zero]
  · exact (pow_le_pow_right₀ (show (1:ℚ)≤2 by norm_num)
      (show 11-max 7 (44-r) ≤ 3 by omega)).trans_eq (by norm_num)
  · exact (pow_le_pow_right₀ (show (1:ℚ)≤2 by norm_num)
      (show 11-max 7 (44-r) ≤ 4 by omega)).trans_eq (by norm_num)

theorem rateNN (a : Fin n) : 0 ≤ ratePer v a := by
  unfold ratePer guardUnits
  positivity

theorem rateUnit (lo : 32 ≤ j) (hi : j ≤ 43) (a : Fin n) :
    v.unit a ≤ ratePer v a * 1 := by
  have s := scaleLate k ⟨j+1,by omega⟩ (by simp;omega)
  change degreeScale k.val (j+1)=1 at s
  rw [Population.unit,s,mul_one_div,mul_one]
  exact div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)

def Appointment (a : Fin n) (X : Bucket n) (t : ℕ) : Prop :=
  (∃ i l u, j < i ∧ t=i+1+l ∧
    (siblingFrame (Event.path k x) i).marker (Event.tapes k X) (i+1) l u a) ∨
  (j < t ∧ ∃ b : Bool, (Event.path k (X a)).site t = Reentry.source ((Event.path k x).site t) b) ∨
  (44 ≤ t ∧ Touches ((Event.path k (X a)).site 44) ((Event.path k x).site 44) ∧
    (Event.path k (X a)).site 44 ≠ (Event.path k x).site 44)

theorem billed (a : Fin n) (X : Bucket n) (hx : v.H a (X a)) (lo : 32 ≤ j) (hi : j ≤ 43)
    (t : ℕ) (paid : Appointment (k:=k) (j:=j) (x:=x) a X t) :
    begins v a ≤ t ∧ bill v a t ≤ ratePer v a := by
  have st := beginsUpper v a
  rcases paid with ⟨i,l,u,time,rfl,touch⟩|⟨time,b,q⟩|⟨bound,hit,ne⟩
  · exact ⟨by omega,(newMarker v a X hx i l u time lo touch).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num))⟩
  · exact ⟨by omega,(sourceFresh v a X hx t b time lo q).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num))⟩
  have age := actualAge v a X hx hi hit ne
  refine ⟨by omega,div_le_div_of_nonneg_right (le_trans ?_ (le_max_right _ _)) (by norm_num)⟩
  unfold guardUnits
  exact pow_le_pow_right₀ (by norm_num) (by omega)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
