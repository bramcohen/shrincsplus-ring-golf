import Uniform2754ChainOrderedProofFresh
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

theorem swapFrame (w : Path) (j i r : ℕ) (s : Site) (d : ℤ)
    (a : (releaseFrame w j r).atSite 0 s d) :
    ∃ d', (d'=d ∨ d'= -d) ∧ (releaseFrame w i r).atSite 0 s d' := by
  by_cases eq : w.dir j=w.dir i
  · exact ⟨d,.inl rfl,by unfold releaseFrame at *;rwa [←eq]⟩
  refine ⟨-d,.inr rfl,?_⟩
  simp only [releaseFrame,FrameOf.atSite,Geometry.same,Geometry.orient,size,pow_zero,one_mul] at a ⊢
  cases h : w.dir j <;> cases g : w.dir i <;> simp [h,g] at eq a ⊢ <;> omega

theorem baseLater (j i r : ℕ) (h : j ≤ i) : baseFee (i+1) r ≤ baseFee (j+1) r := by
  unfold baseFee
  dsimp
  split_ifs <;> omega

theorem markedLater (a : Fin n) (m : a ∈ v.R) (X : Bucket n)
    (hx : v.H a (X a)) (i l : ℕ) (u : ℤ) (time : j < i)
    (touch : (siblingFrame (Event.path k x) i).marker (Event.tapes k X) (i+1) l u a) :
    bill v a (i+1+l) ≤ v.base a/2048 := by
  obtain ⟨pos,top,lo,hi⟩ := v.valid a m
  obtain ⟨d,q,frame⟩ := swapFrame _ j i _ _ _ (v.site a m _ hx)
  obtain ⟨z,sz,last,test⟩ := physicalRelease (by omega) frame touch
  have abs : d.natAbs = (v.d a).natAbs := by rcases q with rfl|rfl <;> simp
  have h := (ageFees (d:=d) (by omega) (by omega) pos (by omega) sz last test).1
  have eq : priorFee d = priorFee (v.d a) := by simp [priorFee,abs]
  rw [eq] at h
  have b := (h.resolve_right (by omega)).trans (Nat.mul_le_mul_right _ (baseLater j i _ time.le))
  have aux : 2^(11-(i+1+l-v.r a)) ≤ dated (j+1) (v.r a) (v.d a) := by
    unfold dated
    rw [show i+1+l-v.r a=i+1-v.r a+l by omega]
    exact le_min b (Nat.pow_le_pow_right (by decide) (by omega))
  have nc := disjoint_right.mp v.separate (mem_union_left v.U m)
  have nu := disjoint_right.mp v.disjoint m
  simp only [bill,begins,if_pos m,Population.base,datedRate,if_neg nc,if_neg nu]
  exact div_le_div_of_nonneg_right (by exact_mod_cast aux) (by norm_num)
#print axioms markedLater
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
