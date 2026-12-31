import Uniform2752LargeFirstPositionCap
import Uniform2752LargeFirstNear

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace BoundaryFrame
open Contacts Donor Paths Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry

def frame (w : Path) (j : ℕ) : FrameOf :=
  ⟨Sibling w j,!(w.dir j)⟩

theorem original (k : Fin 3) (r : Ticket) (j : ℕ) :
    frame (Event.path k r) j = firstFrame k r j := rfl

def edge (w : Path) (j i : ℕ) := if w.dir j then 0 else 2^i

theorem step_mul (s : Site) (b : Bool) (d : ℕ) :
    ((step s b).val * d) % 2049 = (2*s.val*d+b.toNat*d) % 2049 := by
  rw [← add_mul]
  simp only [step]
  rw [Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod]

/-- In the sibling frame only the near endpoint can meet a site
placed relative to the continuing target. -/
theorem shared {w : Path} {j i x u : ℕ} {y : Site}
    (small : 2 * 2^i < 2049) (hx : x ≤ 2^i) (hu : u ≤ 2^i)
    (mark : (frame w j).atSite i y (1024+x))
    (atT : y.val % 2049 = ((w.site (j+1)).val * 2^i + 1024 + u) % 2049) :
    x = 2^i ∧ u = edge w j i := by
  have a := step_mul (w.site j) (!(w.dir j)) (2^i)
  have b := step_mul (w.site j) (w.dir j) (2^i)
  rw [w.follows] at atT
  have e : size i * ((Sibling w j).val : ℤ) = (((Sibling w j).val * 2^i : ℕ) : ℤ) := by
    unfold size
    push_cast
    ring
  have pow : size i = ((2^i : ℕ) : ℤ) := by simp [size]
  unfold frame FrameOf.atSite at mark
  simp only [Geometry.same,orient] at mark
  rw [e] at mark
  simp only [pow] at mark
  unfold Sibling at mark
  cases h : w.dir j <;>
    simp only [h,Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false,
      Bool.false_eq_true,if_true,if_false,zero_mul,one_mul] at mark atT a b <;>
    simp only [edge,h,Bool.false_eq_true,if_true,if_false] <;> omega

end BoundaryFrame
namespace BoundaryFrame
open Contacts

def lands (w : Path) (t h u : ℕ) (y : Site) :=
  y.val % 2049 = ((w.site t).val * 2^h + 1024 + u) % 2049

theorem earlier {w : Path} {t h u : ℕ} {y : Site} (arr : lands w (t+1) h u y) :
    lands w t (h+1) ((w.dir t).toNat * 2^h + u) y := by
  unfold lands at *
  rw [arr,w.follows,add_assoc _ 1024 u,Nat.add_mod,step_mul,← Nat.add_mod,pow_succ]
  apply congrArg (· % 2049)
  ring

def initialZeros (w : Path) (j n : ℕ) :=
  ∀ a < n, w.dir (j+1+a) = !(w.dir j)

theorem boundary_run {w : Path} {j i x : ℕ} {y : Site}
    (small : 2 * 2^i < 2049) (hx : x ≤ 2^i)
    (mark : (frame w j).atSite i y (1024+x))
    (n h u : ℕ) (age : i = n+h) (hu : u ≤ 2^h)
    (arr : lands w (j+1+n) h u y) :
    x = 2^i ∧ initialZeros w j n ∧ u = edge w j h := by
  induction n generalizing h u with
  | zero =>
    simp only [Nat.zero_add] at age
    subst i
    obtain ⟨near,e⟩ := shared small hx hu mark arr
    exact ⟨near,by simp [initialZeros],e⟩
  | succ n ih =>
    have up : (w.dir (j+1+n)).toNat * 2^h + u ≤ 2^(h+1) := by
      cases w.dir (j+1+n) <;> simp [pow_succ] <;> omega
    obtain ⟨near,run,e⟩ := ih (h+1) _ (by omega) up (earlier arr)
    have last : w.dir (j+1+n) = !(w.dir j) ∧ u = edge w j h := by
      have pos : 0 < 2^h := by positivity
      cases a : w.dir (j+1+n) <;> cases b : w.dir j <;>
        simp [a,b,edge,pow_succ] at e ⊢ <;> omega
    refine ⟨near,?_,last.2⟩
    intro a ha
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with lt|rfl
    · exact run a lt
    exact last.1

end BoundaryFrame
#print axioms BoundaryFrame.shared
#print axioms BoundaryFrame.boundary_run
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
