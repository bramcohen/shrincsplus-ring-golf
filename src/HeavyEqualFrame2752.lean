import HeavyEqualRole2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open GuardPower.Exchange PhysicalRanks Target.Owners Donor
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Tips

theorem scale_target (f : FrameOf) (a d : ℕ) (x : Site) (on : f.atSite a x (size a)) :
    same (size d * x.val) (size (a+d) * f.site.val +
      if f.reverse then -(size d) else size (a+d)) := by
  have cur : same x.val (size a * f.site.val +
      if f.reverse then -1 else size a) := by
    cases rev : f.reverse <;> simp [FrameOf.atSite,orient,same,rev] at on ⊢ <;> omega
  unfold same at cur ⊢
  rw [Int.mul_emod,cur,← Int.mul_emod,size_add]
  congr 1
  split <;> ring

theorem end_point (f : FrameOf) (a d : ℕ) (x y : Site)
    (on : f.atSite a x (size a)) (pin : f.atSite (a+d) y (1024+size (a+d))) :
    same y.val (size d * x.val + 1024 + if f.reverse then size d else 0) := by
  have cur := scale_target f a d x on
  cases rev : f.reverse <;>
    simp only [FrameOf.atSite,orient,same,rev,Bool.false_eq_true,if_true,if_false] at cur pin ⊢ <;>
    omega

theorem at_boundary (f : FrameOf) (x y : Site) (m : ℕ) (z : ℤ)
    (small : m ≤ 8) (lo : 0 ≤ z) (hi : z ≤ size m) (pin : f.atSite m y (1024+z))
    (one : f.atSite 0 x 1) (later : ∃ b : ℤ, 0 ≤ b ∧ b ≤ size m ∧
      same y.val (size m * x.val + 1024 + b)) : z = size m := by
  have cap : size m ≤ 256 := size_mono small
  obtain ⟨b,l,h,e⟩ := later
  have cur := scale_target f 0 m x one
  rw [zero_add] at cur
  cases rev : f.reverse <;>
    simp only [FrameOf.atSite,orient,same,rev,Bool.false_eq_true,if_true,if_false] at cur pin e <;>
    omega


end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.scale_target
#print axioms MarkerTerms.Tips.end_point
#print axioms MarkerTerms.Tips.at_boundary
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
