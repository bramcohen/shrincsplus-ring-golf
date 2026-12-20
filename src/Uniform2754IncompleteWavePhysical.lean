import Uniform2754IncompleteWaveBook
import Uniform2754IncompleteWaveOfferDot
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
open _root_.Uniform2754.IncompleteRows (Row Route projection)
variable {B : ℕ} {k : Fin 3} {ι : Type}

theorem Book.physical (book : Book ι k n B) (A : Row t) (D : Fin n → Option Spot)
    (branch : B = 28 ∨ B = 32) (route : Route.allowed t (.cut B)) (lo : 4 ≤ n) (hi : n ≤ 28)
    (mono : ∀ r, Monotone (A.roots.up r)) (c : Checks A.roots)
    {Q : Ticket → Prop} {H : Family n}
    (vis : ∀ i, Exposed k (t+11) (H i))
    (time : ∀ i,t+11+stamp D i≤46) (hj : ∀ i, stamp D i≤9)
    (ex : Exposed k t Q) (target : loose (B/4) Q) (helpers : ∀ i, loose (B/4) (H i)) :
    probability (fun z : Bucket n × Ticket =>
      Event.regular k z.1 z.2 ∧ Q z.2 ∧ history (held k f (t+11) g H D) z.1) ≤
      probability Q * probability (history (held k f (t+11) g H D)) * cutDot A B D := by
  let X := probability Q * probability (history (held k f (t+11) g H D))
  have nn : 0 ≤ X := mul_nonneg (probNN _) (probNN _)
  let Y := X * Invoice.value (projection A.windows n B t)
  have yn : 0 ≤ Y := mul_nonneg nn (by unfold Invoice.value; positivity)
  refine (book.bound (t:=t) Q (held k f (t+11) g H D) (by omega)).trans ?_
  refine le_trans (b:=Y * total A B D) ?_ ?_
  · unfold total
    rw [mul_sum]
    apply sum_le_sum
    intro s hs
    rw [mul_sum]
    apply sum_le_sum
    intro L hL
    have pay := mul_le_mul_of_nonneg_left (book.paid s hs L hL) (multiplierNN A B D s L)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left pay yn)
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i m
    have ok := book.valid s hs L hL i m
    have z := (book.item i).bound (f:=f) (g:=g) A D ok (mem_filter.mp hs).2
      route lo hi vis time hj ex target helpers
    exact z.trans (mul_le_mul_of_nonneg_left ((book.item i).rawBound A D ok
      (mem_powerset.mp hL) route.2.1 hi mono c) yn)
  unfold Y
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (totalBound A D branch hi c) nn

#print axioms Book.physical
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
