import Uniform2754ChainLateProofDpOrigin
import Uniform2754ChainLateProofPointRate

/-! Condition an inactive lane on its path up to the preceding release. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {p : Profile} {x : Ticket} {y : Bucket n} {z : Trace n j}
variable {a : Schedule n j} {r : Fin n → ℕ} {i : Fin n} {t : ℕ}

def pathPrefix (k : Fin 3) (ref : Ticket) (u : ℕ) (v : Ticket) :=
  ∀ d ≤ u, (Event.path k v).site d = (Event.path k ref).site d

def inactive (k : Fin 3) (x ref : Ticket) (u : ℕ) :=
  if u = 0 then offOwner k (Event.owner k x) else pathPrefix k ref u

theorem prefix_exposed {u : ℕ} (ref : Ticket) (hi : u ≤ 46) :
    Exposed k u (pathPrefix k ref u) := by
  intro m hm l v bits h d hd
  rw [Wide.start k v m bits (by omega : d ≤ m) (by omega)]
  exact h d hd

theorem inactive_self (eq : encode k x y a = z) (hi : t ≤ j)
    (mem : i ∈ restart k x y a t) :
    inactive k x (y i) (previous z i t) (y i) := by
  unfold inactive
  split
  next zero =>
    have h := (previous_release eq hi mem).2
    rw [zero] at h
    unfold offOwner
    rw [←firstSite]
    exact h
  next => exact fun _ _ => rfl

theorem inactive_point (plan : admissibleStops k x y a r)
    (eq : encode k x y a = z) (hi : t ≤ j) (ht : t ≤ 46)
    (mem : i ∈ restart k x y a t) (s : Site) {D : ℕ} (dist : rangeCase D)
    (far : distant ((Event.path k x).site t) s D)
    (virgin : Bool) (safe : virgin → previous z i t = 0) :
    let u := previous z i t
    let H := inactive k x (y i) u
    probability (fun v => H v ∧ (Event.path k v).site t = s) /
        rawFactor k x (y i) j u ≤
      probability H * pointRate (Event.width k) t D virgin := by
  dsimp only
  have le := (previous_spec z i t).1
  by_cases zero : previous z i t = 0
  · simp only [zero,inactive,if_true,rawFactor,true_or,div_one]
    exact pointVirgin ht x s virgin far
  have pos := Nat.pos_of_ne_zero zero
  have e : virgin = false := Bool.eq_false_iff.mpr (fun v => zero (safe v))
  obtain ⟨_,m,mp,ml,offset,fee⟩ := previous_offset plan eq hi mem pos
  have keep : ∀ v, pathPrefix k (y i) (previous z i t) v →
      offsetAt (Event.path k x) (Event.path k v) (previous z i t) m := by
    intro v h
    unfold offsetAt
    rw [h _ le_rfl]
    exact offset
  have h := pointReleased (Event.path k x) s pos le ht
    (prefix_exposed (y i) (le.trans ht)) mp ml dist keep far
  have pay : 0 < (releaseFee m : ℚ) := by unfold releaseFee; split_ifs <;> norm_num
  rw [inactive,if_neg zero,fee,e,div_le_iff₀ pay,mul_right_comm]
  exact h

#print axioms inactive_self
#print axioms inactive_point
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
