import Uniform2754IncompleteD1YoungRaw

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem youngExpand {t : ℕ} (ht : t < 8) (r : Row) (s : State) (i next w : ℕ) :
    let n := s.slots r true
    activate r t s i next w true =
      if n = 0 then [] else
        drawList next (s.center+2) w (rebate r t s && !s.pending).toNat s.pending
          (i == s.center && decide (n-1 > 0))
          (n * point r.width t 2049 true) (n * point r.width t 1024 true)
          (n * point r.width (t+1) 1024 true) ((n-1) * point r.width (t+1) 1023 true) := by
  have gate : ¬(if t < r.start then t else t-r.start) ≥ 8 := by split <;> omega
  have flat (d n : ℕ) := youngTotal r t s t d n (by omega)
  have later (d n : ℕ) := youngTotal r t s (t+1) d n (by omega)
  simp only [activate,drawList,flat,later,decide_eq_false gate,Bool.false_or,Bool.true_or,
    Bool.and_true,Bool.false_and,Bool.false_eq_true,if_false,if_true,List.flatMap_cons,
    List.flatMap_nil,List.nil_append,List.append_nil]
  cases (i == s.center) <;> simp

theorem youngActive {t : ℕ} (ht : t < 8) (r : Row) (s : State) (i next w : ℕ)
    (f : Move → ℚ) :
    ((activate r t s i next w true).map (takeFee f)).sum =
      (((youngDraw r t s i next w).map (restoreSlots (s.slots r true))).map (takeFee f)).sum := by
  have defn : youngDraw r t s i next w =
      drawList next (s.center+2) w (rebate r t s && !s.pending).toNat s.pending (i == s.center)
        (point r.width t 2049 true) (point r.width t 1024 true)
        (point r.width (t+1) 1024 true) (point r.width (t+1) 1023 true) := rfl
  rw [youngExpand ht,defn,drawListScale]
  generalize s.slots r true = n
  rcases (by omega : n = 0 ∨ n = 1 ∨ 1 < n) with rfl|rfl|many
  · simp only [if_true,List.map_nil,List.sum_nil,zero_mul,drawListZero]
  · simp only [if_neg (by decide : ¬(1:ℕ) = 0),show (1:ℕ)-1 = 0 by rfl,zero_mul,
      decide_eq_false (by decide : ¬(0:ℕ) > 0),Bool.and_false]
    exact (drawListOne _ _ _ _ _ _ _ _ _ _).symm
  rw [if_neg (by omega),decide_eq_true (by omega : n-1 > 0),Bool.and_true]

#print axioms youngActive
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
