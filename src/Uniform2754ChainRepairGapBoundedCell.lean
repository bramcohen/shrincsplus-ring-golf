import Uniform2754ChainRepairGapSlicePaid
import Uniform2754ChainRepairGapWord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Forest
open Paired.Forest
variable {b c : ℕ} {i : Fin 63} {z : Core k}
variable {A : Fin n → Finset (Core k)} {M : Fin n → ℚ} {g g₀ : Fin n → Paired.Status}
    {d : Fin n → ℤ} {inner : Fin n} {T : Finset (Fin n)}

theorem boundedCell (p : Packet k A (routeOf k z) (4*b+c) M g d inner) (hj : 4*b+c<26)
    (w : WindowPlan (4*b+c) i) (hw : w.depth  ≤  11) (l : ℕ) (s : Paired.Ranks (Fin n))
    (hc : c<4) (t : Change b c g₀ g T)
    (lo : 29  ≤  n) (hi : n  ≤  73) {v : ℕ → ℕ} (cert : Plan.Projected n B v)
    (cut : 4*b+c+12  ≤  B) (pre : l  ≤  B/4)
    {u : ℚ} {m : ℕ} (route : Route n (4*b+c+1) m u) (start : 4*b+c+1  ≤  m) (stop : m  ≤  B)
    {D o R : ℚ} (hd : 1  ≤  D) (ho : 0  ≤  o) (hr : 0  ≤  R)
    (roll : ∀ h,partFee k g₀ b c T.card h   ≤   R * o^h)
    (Z : Scale) (zero : ∀ r,Z.V r 0=0) (W : ℕ → ℚ)
    (layout : ∀ h  ≤  n,h≠1 → ∃ (J : Finset Layout) (x : ℚ),
      let F := singleRoster p hj w hw l s
      (∀ a,key F a∈J) ∧ 0  ≤  x ∧ 0<x^h ∧ R*cost F J D o x (Grouped.read Z h)/x^h   ≤   W h)
    {q : ℚ} (ceiling : Grouped.linear (Coins.Integers.census v) (4*b+c+12) B m u n W  ≤ 
      D^(need n (4*b+c+12) w.depth w.width)*q)
    (S : Fin n → Finset (Core k)) (fit : ∀ a,S a⊆A a) :
    ∑ a∈Fintype.piFinset S,fixedCell (4*b+c) l z s (lengthEvent (4*b+c) i) a  ≤ 
      (∏ a,M a)*q := by
  apply cellPrice _ _ _ _ _ _ A fit
  have e := singlePaid p hj w hw l s hc t lo hi cert cut pre route start stop hd ho hr
    roll Z zero W layout
  have nn : 0 ≤ partBase k M (4*b+c) l z s :=
    mul_nonneg (volPos ..).le
      (prod_nonneg fun a _ => div_nonneg ((Nat.cast_nonneg _).trans (p.stage a).mass) (by positivity))
  have h := e.trans (mul_le_mul_of_nonneg_left ceiling nn)
  rw [mul_left_comm] at h
  exact le_of_mul_le_mul_left h (pow_pos (by linarith : 0<D) _)
#print axioms boundedCell
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

