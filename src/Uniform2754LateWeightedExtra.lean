import Uniform2754LateWeightedBundle

/-! The costs from both classes of first draw fit a single quadratic. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


def Rates.line (p : Rates) (y : ℕ) : Quad := ⟨p.plain * y,p.old-p.plain,0⟩
def Rates.cross (p q : Rates) (y : ℕ) :=
  Quad.product (p.plain*y) (p.old-p.plain) (q.plain*y) (q.old-q.plain)

theorem Rates.eval_line (p : Rates) (y x : ℕ) :
    (p.line y).eval x = p.total y x := by simp [Rates.line,Quad.eval,Rates.total]

theorem Rates.eval_cross (p q : Rates) (y x : ℕ) :
    (p.cross q y).eval x = p.total y x * q.total y x :=
  Quad.eval_product _ _ _ _ _

namespace Stage
variable (B : Stage)
def rateAt (date dist limit : ℕ) := rates B.r B.t B.A.U B.D.L date dist limit

def extra (i n y : ℕ) :=
  let near := (B.rateAt B.t 2049 9).line y
  let far := (B.rateAt B.t 1024 9).line y
  let pair := (B.rateAt (B.t+1) 1024 8).cross (B.rateAt (B.t+1) 1023 8) y
  ((near.scale (B.near n)).add (far.scale (B.far n))).add
    (pair.scale (if i = B.k then B.pair n else 0))

end Stage
variable {A : Tariff} {D : Grid} {s : State} {r : Row} {t y : ℕ}

theorem combined_nn (ok : A.Good) (gd : D.Good) (date dist limit : ℕ) :
    0 ≤ combined r t s A.U D.L date dist limit :=
  add_nonneg (draw_nn ok.u gd.l _ _) (draw_nn ok.u gd.l _ _)

theorem extra_bound (ok : A.Good) (gd : D.Good) (h : Room r s)
    (size : r.lanes-s.busy ≤ y) (d i n : ℕ) :
    let B := stage A r t D s d
    singleFee B s n false + bothFee B s i n false +
      (singleFee B s n true + bothFee B s i n true) ≤
        (B.extra i n y).eval (min (inactive r t s) y : ℕ) := by
  let B := stage A r t D s d
  have good : B.Good := ⟨ok,gd⟩
  have cost (date dist limit : ℕ) :=
    pool_price (t := t) (d := date) (dist := dist) (limit := limit) ok.u gd.l h size
  have nn := combined_nn (r := r) (t := t) (s := s) ok gd
  have hp : 0 ≤ if i = B.k then B.pair n else 0 := by
    split
    · exact good.pair_nn n
    · exact le_rfl
  dsimp only [Stage.extra]
  rw [Quad.eval_add,Quad.eval_add,Quad.eval_scale,Quad.eval_scale,Quad.eval_scale,
    Rates.eval_line,Rates.eval_line,Rates.eval_cross]
  refine le_trans ?_ (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (cost t 2049 9) (good.near_nn n))
    (mul_le_mul_of_nonneg_left (cost t 1024 9) (good.far_nn n)))
    (mul_le_mul_of_nonneg_left (mul_le_mul (cost (t+1) 1024 8) (cost (t+1) 1023 8)
      (nn _ _ _) ((nn _ _ _).trans (cost _ _ _))) hp))
  apply le_of_eq
  dsimp only [singleFee,bothFee,pairFee,B,stage,combined]
  by_cases e : i = s.center <;> simp only [e,if_true,if_false] <;> ring

#print axioms extra_bound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
