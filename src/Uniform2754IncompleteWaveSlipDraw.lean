import Uniform2754IncompleteWaveSlip
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
namespace Slip

theorem scaleInj (c : ℚ≥0) : Function.Injective (scale (n:=n) c) :=
  fun _ _ eq => (scale.inj eq).2

theorem pickInj (t : Test) : Function.Injective (pick (n:=n) t) :=
  fun _ _ eq => (pick.inj eq).2

theorem sideInj (b : Bool) : Function.Injective (side (n:=n) b) :=
  fun _ _ eq => (side.inj eq).2

theorem apart (X Y : Finset (Slip n)) :
    Disjoint (X.image (side false)) (Y.image (side true)) := by
  apply disjoint_left.mpr
  intro a hx hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp hx
  obtain ⟨y,_,eq⟩ := mem_image.mp hy
  cases eq

end Slip

theorem Scheme.slipDraw (S : Scheme) (p : Fits n) (A : Finset (Fin n))
    (k : Finset (Fin n) → ℚ≥0) :
    S.draw p A k = ∑ z ∈ S.slips A, if z.fits p then z.weight * k z.names else 0 := by
  induction S generalizing A k with
  | grant => simp [draw,slips,Slip.fits,Slip.weight,Slip.names]
  | fail => simp [draw,slips]
  | test t =>
    rw [draw,slips,sum_image (Slip.pickInj t).injOn]
    simp [Slip.fits,Slip.weight,Slip.names]
  | scale c u ih =>
    rw [draw,ih,mul_sum,slips,sum_image (Slip.scaleInj c).injOn]
    apply sum_congr rfl
    intro z _
    simp [Slip.fits,Slip.weight,Slip.names,mul_ite,mul_assoc]
  | add u v ih jh =>
    rw [draw,ih,jh,slips,sum_union (Slip.apart ..),sum_image (Slip.sideInj false).injOn,
      sum_image (Slip.sideInj true).injOn]
    rfl
  | join u v ih jh =>
    rw [draw,ih,slips,sum_image Slip.packInj.injOn,sum_sigma]
    apply sum_congr rfl
    intro z _
    rw [jh]
    by_cases h : z.fits p
    · rw [if_pos h,mul_sum]
      apply sum_congr rfl
      intro y _
      simp [Slip.pack,Slip.fits,Slip.names,Slip.weight,h,mul_ite,mul_assoc]
    simp [Slip.pack,Slip.fits,h]

#print axioms Scheme.slipDraw
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
