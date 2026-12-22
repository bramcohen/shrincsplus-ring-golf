import Uniform2754LateWeightedStage
import Uniform2754LateWeightedPieces

/-! Regroup the skip, leave and join costs by point rate. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


variable {A : Tariff} {D : Grid} {s : State} {r : Row} {t n b : ℕ} {a : Bool}

def cost (A : Tariff) (r : Row) (t : ℕ) (D : Grid) (s : State) (d : ℕ) :=
  quoted r t s d (value A r (t+1) D)

def singleFee (B : Stage) (s : State) (n : ℕ) (a : Bool) :=
  B.near n * draw B.r B.t s B.A.U B.D.L B.t 2049 9 a (s.slots B.r a) +
    B.far n * draw B.r B.t s B.A.U B.D.L B.t 1024 9 a (s.slots B.r a)

theorem direct_sum (gd : D.Good) (le : t ≤ r.last) (h : Valid r t s)
    (small : n ≤ s.busy) (d : ℕ)
    (all : ∀ w ∈ direct r t s n b a, Reach r t s w) :
    let B := stage A r t D s d
    ((direct r t s n b a).map (cost A r t D s d)).sum =
      common A r t D s * B.weight n b * singleFee B s n a := by
  dsimp only
  unfold direct at all ⊢
  dsimp only at all ⊢
  split at all
  next yes =>
    simp only [if_pos yes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,cost]
    have h1 := factor (A := A) gd le h (all _ (.head _)) d small (used := 0) rfl
    have h2 := factor (A := A) gd le h (all _ (.tail _ (.head _))) d small (used := 0) rfl
    have h3 := factor (A := A) gd le h (all _ (.tail _ (.tail _ (.head _)))) d small
      (used := 1) rfl
    rw [h1,h2,h3]
    unfold singleFee Stage.near Stage.far
    rw [discounted_eq]
    dsimp only [draw,stage,Stage.go,Stage.weight,Stage.P,residual]
    rw [if_pos yes,if_pos yes]
    simp only [
      State.busy,pow_zero,div_one,pow_one,Nat.cast_mul,Nat.cast_add,
      pow_add,unit,Nat.cast_pow,Nat.cast_ofNat]
    rw [scale_eq gd.l]
    have hp := phi_pos (r := r) (t := t) gd.l
    field_simp
    ring
  next no =>
    simp only [if_neg no,List.map_nil,List.sum_nil,singleFee,stage]
    unfold draw
    rw [if_neg no,if_neg no,mul_zero,mul_zero,add_zero,mul_zero]

#print axioms direct_sum
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
