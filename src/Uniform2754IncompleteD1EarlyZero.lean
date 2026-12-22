import Uniform2754IncompleteD1SplitShift

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem earlyPoint {u t dist : ℕ} (hu : 1 < u) (hi : u ≤ 64)
    (ht : t ≤ 1) (hd : 1023 ≤ dist) (fresh : Bool) : point u t dist fresh = 0 := by
  have lo : 0 < (u-1)*2^t := Nat.mul_pos (by omega) (by positivity)
  have h : ¬ dist < u*2^t := by
    have e := Nat.mul_le_mul hi (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
    omega
  have e : (u-1)*2^t-1 < (u-1)*2^t := Nat.sub_lt lo (by decide)
  simp [point,h,show t < 9 by omega,ceilDiv,Nat.div_eq_of_lt e]

theorem earlyTotal {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64) (s : State)
    (a : Bool) {t dist : ℕ} (ht : t ≤ 1) (hd : 1023 ≤ dist) (size : ℕ) :
    s.total r 0 a t dist size = 0 := by
  simp [State.total,earlyPoint lo hi ht hd]

theorem earlyActivation {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64)
    {s : State} {i next w : ℕ} {a : Bool} {v : Move}
    (hv : v ∈ activate r 0 s i next w a) : v.weight = 0 := by
  unfold activate at hv
  simp only [earlyTotal lo hi s a (show 0 ≤ 1 by decide) (show 1023 ≤ 1024 by decide),
    earlyTotal lo hi s a (show 0 ≤ 1 by decide) (show 1023 ≤ 2049 by decide),
    earlyTotal lo hi s a (show 1 ≤ 1 by decide) (show 1023 ≤ 1024 by decide),
    add_zero,mul_zero,zero_mul,Nat.zero_sub,ite_self] at hv
  by_cases empty : s.slots r a = 0
  · rw [if_pos empty] at hv
    contradiction
  rw [if_neg empty,List.mem_append] at hv
  rcases hv with direct | pair
  · split at direct
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at direct
      rcases direct with rfl|rfl|rfl <;> rfl
    contradiction
  split at pair
  · obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp pair
    split at hc
    · rw [List.mem_singleton] at hc
      subst v
      rfl
    contradiction
  contradiction

#print axioms earlyActivation
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
