import Uniform2754IncompleteWaveRated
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
open Terminal

theorem innerTurn {a w : Path} {i : ℕ} (hit : Partial.markAt a w i 0 1)
    (quiet : (Reentry.event a w (i+1)).arrival = false) :
    a.dir (i+1) = w.dir (i+1) := by
  have u := Partial.origin w i
  have v := hit.2.2
  have alt : Geometry.same ((a.site (i+1)).val : ℤ) ((w.site (i+1)).val + 1024) ∨
      Geometry.same ((a.site (i+1)).val : ℤ) ((w.site (i+1)).val + 1025) := by
    cases e : (Partial.frame w i).reverse <;>
      simp only [FrameOf.atSite,unitTape,Nat.add_zero,Geometry.orient,e,Bool.false_eq_true,
        if_true,if_false,size,pow_zero,one_mul,Geometry.same] at u v ⊢ <;> omega
  have ne : a.site (i+1) ≠ w.site (i+1) := by
    intro eq
    rw [eq] at alt
    unfold Geometry.same at alt
    omega
  simp only [Reentry.event,emit,if_neg ne] at quiet
  unfold Geometry.same at alt
  by_contra h
  cases x : a.dir (i+1) <;> cases y : w.dir (i+1) <;>
    simp only [x,y,Bool.not_true,Bool.not_false] at h quiet <;> try contradiction
  all_goals
    split_ifs at quiet <;> simp [Event.arrival,step,Fin.ext_iff] at *; omega

#print axioms innerTurn
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
