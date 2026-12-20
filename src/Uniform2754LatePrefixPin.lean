import Uniform2754LatePrefixPoints
import Uniform2754HighSourceTurnExact

/-! Pinning an inactive lane to a service site leaves the current turn
unseen. The return price is charged against the previous release fee.
A positive point event must also satisfy the minimum return age. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Prefix
variable {r t : ℕ} {H : Ticket → Prop}

def pin (k : Fin 3) (t : ℕ) (H : Ticket → Prop) (s : Site) (y : Ticket) :=
  H y ∧ (Event.path k y).site t = s

theorem pin_ready (free : Exposed k r H) (time : r ≤ t) (hi : t ≤ 46) (s : Site) :
    Exposed k t (pin k t H s) :=
  (free.later time).both (exposedSite k hi s)

theorem pin_turn (free : Exposed k r H) (time : r ≤ t) (hi : t < 46) (s : Site) (c : Bool) :
    probability (fun y => pin k t H s y ∧ Event.turn y t = c) =
      probability (pin k t H s) * (1/2) :=
  turnExact (pin_ready free time hi.le s) hi c

structure Release (k : Fin 3) (w : Path) (r : ℕ) (H : Ticket → Prop) (d : ℤ) : Prop where
  pos : 0 < r
  nz : d ≠ 0
  small : d.natAbs ≤ 4
  ready : Exposed k r H
  site : ∀ y, H y → shifted (w.site r) ((Event.path k y).site r) d

variable {w : Path} {d : ℤ} {s : Site} {g : GoalSite}

theorem Release.age (h : Release k w r H d) (time : r ≤ t)
    (far : distanceAtLeast (w.site t) s g.distance) {y : Ticket} (hy : pin k t H s y) :
    r + 8 ≤ t ∧ (g = .center → r + 9 ≤ t) ∧
    2^(11-(t-r)) ≤ priorFee d * g.mult := by
  obtain ⟨ok,rfl⟩ := hy
  obtain ⟨gap,center,cost⟩ := returnFee h.nz h.small g (reaches time h.nz (h.site y ok) far)
  exact ⟨by omega,fun e => by have := center e; omega,cost⟩

theorem Release.price (h : Release k w r H d) (time : r ≤ t) (hi : t ≤ 46)
    (far : distanceAtLeast (w.site t) s g.distance) :
    probability (pin k t H s) ≤ probability H * (priorFee d * rate k t g false) := by
  by_cases ex : ∃ y, pin k t H s y
  · obtain ⟨y,hy⟩ := ex
    obtain ⟨lo,_,cost⟩ := h.age time far hy
    refine (pointAfter h.ready time hi s).trans (mul_le_mul_of_nonneg_left ?_ (probNN _))
    have pos := h.pos
    have age : 9 ≤ t := by omega
    have step : (1:ℚ) / 2^min 11 (t-r) = (2:ℚ)^(11-(t-r))/2048 := by
      rw [div_eq_div_iff (by positivity) (by norm_num),one_mul,←pow_add,
        show 11-(t-r) + min 11 (t-r) = 11 by omega]
      norm_num
    rw [step]
    refine le_trans (div_le_div_of_nonneg_right ?_ (by norm_num : (0:ℚ) ≤ 2048))
      (show (priorFee d : ℚ) * g.mult / 2048 ≤ _ from ?_)
    · exact_mod_cast cost
    · rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (released_le_rate k age g) (Nat.cast_nonneg _)
  · have zero : probability (pin k t H s) = 0 := by
      unfold probability avg
      rw [sum_eq_zero,zero_div]
      exact fun y _ => if_neg (fun e => ex ⟨y,e⟩)
    rw [zero]
    exact mul_nonneg (probNN _) (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

#print axioms pin_turn
#print axioms Release.price
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
