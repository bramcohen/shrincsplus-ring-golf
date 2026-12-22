import Uniform2754LateWeightedGrid

/-! Factor the common cost out of a single transition. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


open Rank

variable {A : Tariff} {D : Grid} {s : State} {r : Row} {t : ℕ} {w : Move}

def residual (A : Tariff) (r : Row) (t : ℕ) (D : Grid) (s : State)
    (d base used : ℕ) (w : Move) :=
  phi r t D.L ^ (s.busy-base) * ((w.weight : ℚ) / 2^w.shift) *
    (delta r t A.U D.L ^ w.added / phi r t D.L ^ used) *
    child A r t D s.center d (seen r t s) w.center w.pending w.extra w.fresh w.check

theorem factor (gd : D.Good) (le : t ≤ r.last) (h : Valid r t s)
    (g : Reach r t s w) (d : ℕ) {base used : ℕ} (small : base ≤ s.busy)
    (eq : w.center + 2*w.pending.toNat = base + used) :
    quoted r t s d (value A r (t+1) D) w =
      common A r t D s * residual A r t D s d base used w := by
  unfold quoted value
  rw [bare_entry gd.l h.toRoom g small eq,bare_fee _ _ _ le,seen_next h g]
  unfold common residual child budget succRun
  dsimp only [bare]
  ring

theorem scale_pair (hl : 1 ≤ D.L) (a b : Bool) :
    delta r t A.U D.L ^ (a.toNat+b.toNat) / phi r t D.L ^ 2 =
      scaling r t A.U D.L a * scaling r t A.U D.L b := by
  rw [scale_eq hl,scale_eq hl,pow_add,pow_two,div_mul_div_comm]

#print axioms factor
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
