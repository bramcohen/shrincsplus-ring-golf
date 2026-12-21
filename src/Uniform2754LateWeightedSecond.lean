import Uniform2754LateWeightedDirect

/-! The second draw may have one fewer slot than the first draw. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


variable {A : Tariff} {D : Grid} {s : State} {r : Row} {t n b : ℕ} {a c : Bool}

def pairFee (B : Stage) (s : State) (n : ℕ) (a c : Bool) :=
  B.pair n * draw B.r B.t s B.A.U B.D.L (B.t+1) 1024 8 a (s.slots B.r a) *
    draw B.r B.t s B.A.U B.D.L (B.t+1) 1023 8 c (s.slots B.r c)

theorem second_sum (ok : A.Good) (gd : D.Good) (le : t ≤ r.last) (h : Valid r t s)
    (small : n ≤ s.busy) (d : ℕ) (yes : (a || age r t ≥ 8) = true)
    (all : ∀ w ∈ second r t s n b a c, Reach r t s w) :
    let B := stage A r t D s d
    ((second r t s n b a c).map (cost A r t D s d)).sum ≤
      common A r t D s * B.weight n b * pairFee B s n a c := by
  dsimp only
  have good : (stage A r t D s d).Good := ⟨ok,gd⟩
  have hc := mul_nonneg (common_nn (r := r) (t := t) (s := s) ok gd) (good.weight_nn n b)
  have hp := good.pair_nn n
  unfold second at all ⊢
  dsimp only at all ⊢
  split at all
  next test =>
    have outer := (Bool.and_eq_true _ _ |>.mp test).1
    simp only [if_pos test,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,cost]
    have hf := factor (A := A) gd le h (all _ (.head _)) d small (used := 2) rfl
    rw [hf]
    unfold pairFee
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (draw_le ok.u gd.l c (Nat.sub_le _ (a == c).toNat))
        (mul_nonneg hp (draw_nn ok.u gd.l _ _))) hc)
    dsimp only [stage,Stage.weight,Stage.P,Stage.pair,Stage.go,residual,draw]
    rw [if_pos yes,if_pos outer,scale_pair (A := A) gd.l]
    simp only [State.busy,Nat.cast_mul,pow_add,unit,Nat.cast_pow,Nat.cast_ofNat]
    exact le_of_eq (by ring)
  next no =>
    rw [if_neg no,List.map_nil,List.sum_nil]
    exact mul_nonneg hc (mul_nonneg (mul_nonneg hp (draw_nn ok.u gd.l _ _))
      (draw_nn ok.u gd.l _ _))

#print axioms second_sum
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
