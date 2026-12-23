import Uniform2754LatePrefixFold
import Uniform2754LatePrefixSlots
import Mathlib.Data.Nat.Basic

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem quietPoint {u t dist : ℕ} (hu : 1 < u) (hi : u ≤ 64)
    (ht : t ≤ 4) (hd : 1024 ≤ dist) (fresh : Bool) : point u t dist fresh = 0 := by
  have lo : 0 < (u-1)*2^t := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  have h : ¬ dist < u*2^t := by
    have e := Nat.mul_le_mul hi (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
    omega
  have e : (u-1)*2^t-1 < (u-1)*2^t := Nat.sub_lt lo (by decide)
  simp [point,h,show t < 9 by omega,ceilDiv,Nat.div_eq_of_lt e]

theorem quietTotal {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64) (s : State)
    (a : Bool) (date : ℕ) {t dist : ℕ} (ht : t ≤ 4) (hd : 1024 ≤ dist) (size : ℕ) :
    s.total r date a t dist size = 0 := by
  simp [State.total,quietPoint lo hi ht hd]

theorem quietActivation {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64)
    {t : ℕ} (ht : t ≤ 3) {s : State} {i next w : ℕ} {a : Bool} {v : Move}
    (hv : v ∈ activate r t s i next w a) : v.weight = 0 := by
  unfold activate at hv
  simp only [quietTotal lo hi s a t (show t ≤ 4 by omega) (show 1024 ≤ 1024 by decide),
    quietTotal lo hi s a t (show t ≤ 4 by omega) (show 1024 ≤ 2049 by decide),
    quietTotal lo hi s a t (show t+1 ≤ 4 by omega) (show 1024 ≤ 1024 by decide),
    Nat.add_zero,Nat.mul_zero,Nat.zero_mul] at hv
  by_cases empty : s.slots r a = 0
  · rw [if_pos empty] at hv
    contradiction
  rw [if_neg empty,List.mem_append] at hv
  generalize (if t < r.start then t else t-r.start) = age at hv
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

#print axioms quietActivation
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
