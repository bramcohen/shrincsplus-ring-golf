import Uniform2754LateWeightedSecond

/-! Combine the two possible classes of second draw. Keeping the pair
allowance with fewer than two slots only increases the bound. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


def bothFee (B : Stage) (s : State) (i n : ℕ) (a : Bool) :=
  if i = B.k then pairFee B s n a false + pairFee B s n a true else 0

theorem pairFee_nn {B : Stage} (good : B.Good) (s : State) (n : ℕ) (a c : Bool) :
    0 ≤ pairFee B s n a c :=
  mul_nonneg (mul_nonneg (good.pair_nn n) (draw_nn good.ok.u good.gd.l _ _))
    (draw_nn good.ok.u good.gd.l _ _)

theorem bothFee_nn {B : Stage} (good : B.Good) (s : State) (i n : ℕ) (a : Bool) :
    0 ≤ bothFee B s i n a := by
  unfold bothFee
  split
  · exact add_nonneg (pairFee_nn good _ _ _ _) (pairFee_nn good _ _ _ _)
  · exact le_rfl

theorem singleFee_nn {B : Stage} (good : B.Good) (s : State) (n : ℕ) (a : Bool) :
    0 ≤ singleFee B s n a :=
  add_nonneg (mul_nonneg (good.near_nn n) (draw_nn good.ok.u good.gd.l _ _))
    (mul_nonneg (good.far_nn n) (draw_nn good.ok.u good.gd.l _ _))

variable {A : Tariff} {D : Grid} {s : State} {r : Row} {t i n b : ℕ} {a : Bool}

theorem double_sum (ok : A.Good) (gd : D.Good) (le : t ≤ r.last) (h : Valid r t s)
    (small : n ≤ s.busy) (d : ℕ)
    (all : ∀ w ∈ doubleDraw r t s i n b a, Reach r t s w) :
    let B := stage A r t D s d
    ((doubleDraw r t s i n b a).map (cost A r t D s d)).sum ≤
      common A r t D s * B.weight n b * bothFee B s i n a := by
  dsimp only
  have good : (stage A r t D s d).Good := ⟨ok,gd⟩
  unfold doubleDraw at all ⊢
  split at all
  next test =>
    obtain ⟨eq,yes⟩ := (Bool.and_eq_true _ _).mp test
    have e : i = (stage A r t D s d).k := eq_of_beq eq
    rw [if_pos test,bothFee,if_pos e,mul_add]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,
      List.sum_append] at all ⊢
    exact add_le_add (second_sum ok gd le h small d yes
      fun w hw => all w (List.mem_append_left _ hw))
      (second_sum ok gd le h small d yes fun w hw => all w (List.mem_append_right _ hw))
  next no =>
    rw [if_neg no,List.map_nil,List.sum_nil]
    exact mul_nonneg (mul_nonneg (common_nn ok gd) (good.weight_nn n b))
      (bothFee_nn good _ _ _ _)

theorem activate_sum (ok : A.Good) (gd : D.Good) (le : t ≤ r.last) (h : Valid r t s)
    (small : n ≤ s.busy) (d : ℕ)
    (all : ∀ w ∈ activate r t s i n b a, Reach r t s w) :
    let B := stage A r t D s d
    ((activate r t s i n b a).map (cost A r t D s d)).sum ≤
      common A r t D s * B.weight n b * (singleFee B s n a + bothFee B s i n a) := by
  dsimp only
  have good : (stage A r t D s d).Good := ⟨ok,gd⟩
  rw [activate_eq] at all ⊢
  split at all
  next z =>
    rw [if_pos z,List.map_nil,List.sum_nil]
    exact mul_nonneg (mul_nonneg (common_nn ok gd) (good.weight_nn n b))
      (add_nonneg (singleFee_nn good _ _ _) (bothFee_nn good _ _ _ _))
  next nz =>
    rw [if_neg nz,List.map_append,List.sum_append,mul_add,
      direct_sum gd le h small d (fun w hw => all w (List.mem_append_left _ hw))]
    exact add_le_add le_rfl (double_sum ok gd le h small d
      fun w hw => all w (List.mem_append_right _ hw))

#print axioms activate_sum
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
