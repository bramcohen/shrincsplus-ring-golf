import HeavyEarlyRound2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Early

open LoadFamily
variable {r : Row} {t i : ℕ} {s : State} {v : Move}

def dest (r : Row) (t : ℕ) (s : State) (v : Move) :=
  masked ((target r t s {} v).reset r (t+1)) {}

theorem dest_center (r : Row) (t : ℕ) (s : State) (v : Move) :
    (dest r t s v).center = v.center := by
  unfold dest State.reset
  split <;> rfl

theorem uniform_fit (ok : Counts r s) (lt : t < r.last)
    (hi : i ≤ s.center) (hv : v ∈ uniformMoves r t s i) : FitsMove r s i v := by
  obtain ⟨mode,hm,hv⟩ := List.mem_flatMap.mp hv
  exact fits_moves ok hi (fun e => (lt.ne e).elim) 1 mode (List.mem_range.mp hm) hv

theorem dest_ok (fit : FitsMove r s i v) (t : ℕ) : Counts r (dest r t s v) := by
  have h := (fit.target {} (Nat.zero_le _) t).reset (t+1)
  exact ⟨h.busy,h.count,Nat.zero_le _⟩

def cost (r : Row) (t : ℕ) (k j : ℕ) (c : Check) (m part : Marks) (w : ℕ) :=
  fees r (t+1) {center := j, count := 0}
    (routeMarks (t%4) (min k 4) c m part).sort w

theorem move_eq (op : closing r t = false) (cl : closing r (t+1) = true)
    (fit : FitsMove r s i v) (m part : Marks) (hp : part.active.length ≤ i)
    (w : ℕ) (f : State → ℚ) :
    (w : ℚ) * reward rankPrice r t (step rankPrice r (t+1) f)
      (masked s m) (quietMarks (masked s m) part) v =
    factor v * linear r (t+1) (dest r t s v)
      (cost r t s.center v.center v.check m part w) f := by
  let a := (routeMarks (t%4) (min s.center 4) v.check m part).sort
  have ha : a.active.length ≤ (dest r t s v).center := by
    rw [dest_center]
    have e := fit.update (quietMarks (masked s m) part) hp (2^(t%4))
    rw [updateBucket] at e
    simpa only [a,Marks.sort,List.length_mergeSort] using e
  rw [maskReward,maskPay,if_neg (by simp [op]),mul_left_comm]
  have e : (masked (target r t s {} v) a).reset r (t+1) =
      masked (dest r t s v) a := maskedReset _ _ _ _
  rw [source_eq cl _ _ _ e ha]

#print axioms dest_center
#print axioms uniform_fit
#print axioms dest_ok
#print axioms move_eq
end ClosePool.Early
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
