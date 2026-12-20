import Uniform2754LatePrefixStep

/-! The binomial initial distribution followed by rational continuation
values is bounded by the output of the integer forward fold. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
variable (price : Price) (r : Row) (a h m : ℕ)

def back : ℕ → State → ℚ
  | 0 => terminal r a h m
  | u+1 => step price r (r.last-u) (back u)

def future (t : ℕ) : State → ℚ := back price r a h m (r.last+1-t)

theorem back_nn (u : ℕ) : ∀ s, 0 ≤ back price r a h m u s := by
  induction u with
  | zero =>
    intro s
    rw [back]
    unfold terminal
    split <;> norm_num
  | succ u ih => exact step_nn _ _ _ _ ih

theorem future_step {t : ℕ} (le : t ≤ r.last) :
    future price r a h m t = step price r t (future price r a h m (t+1)) := by
  unfold future
  rw [show r.last+1-t = r.last-t+1 by omega, back,
      show r.last-(r.last-t)=t by omega, Nat.add_sub_add_right]

theorem future_bound :
    value (future price r a h m 0) (initial r) ≤ (numerator price r a h m : ℚ) := by
  apply forward _ _ _ _ _ (future price r a h m)
  · rw [future,Nat.sub_self,back]
  intro t le v _
  rw [future_step price r a h m le]
  exact step_bound price r t v.1 v.2 _ (back_nn _ _ _ _ _ _)

def root (r : Row) (f : State → ℚ) : ℚ :=
  ((List.range (r.lanes+1)).map fun k =>
    (r.lanes.choose k : ℚ) * ((r.width-1 : ℕ) : ℚ)^(r.lanes-k) / (r.width : ℚ)^r.lanes *
      f ⟨k,k,false,0,0,{}⟩).sum

theorem root_bound (pos : 0 < r.width) (f : State → ℚ) (nn : ∀ s, 0 ≤ f s) :
    root r f ≤ value f (initial r) / 2^256 := by
  unfold root initial value
  rw [List.map_map]
  induction List.range (r.lanes+1) with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,add_div]
    apply add_le_add _ ih
    dsimp only [Function.comp_apply]
    rw [mul_div_right_comm _ _ ((2:ℚ)^256)]
    exact mul_le_mul_of_nonneg_right (initial_bound _ _ _ pos) (nn _)

theorem backward (pos : 0 < r.width) :
    root r (future price r a h m 0) ≤ (numerator price r a h m : ℚ) / 2^256 :=
  (root_bound r pos _ (back_nn price r a h m _)).trans
    (div_le_div_of_nonneg_right (future_bound price r a h m) (by positivity))

#print axioms backward
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
