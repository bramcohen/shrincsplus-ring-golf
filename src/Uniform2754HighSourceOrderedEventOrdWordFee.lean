import Uniform2754HighSourceOrderedEventOrdWordForward
import Uniform2754HighSourceOrderedEventOrdForestGammaSites

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open ForestMass
noncomputable section
set_option maxHeartbeats 1400000

variable (w : ℕ → Bool)
local notation "Z" => Forest.Off

def parentCC (t : ℕ) : Z := -2 * Forest.eps w (t-1) + ((w (t-1)).toNat : Z)
def winCC (t : ℕ) : Z := -2 * Forest.eps w t

theorem X_eq (t : ℕ) : (X (w (t-2)) (w (t-1)) : Z) = 2 * parentCC w t - 2 := by
  have hu : child (w (t-1)) (root (w (t-2))) 1 ≤ 2049 :=
    (Nat.mod_lt _ (by decide : 0 < 2049)).le
  rw [show t-2 = t-1-1 by omega] at hu ⊢
  rw [X,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_sub hu,← root_val,← child_val,
      ZMod.natCast_zmod_val,Forest.kidsd,parentCC]
  push_cast
  rw [show (2049:Z) = 0 by decide]
  ring

theorem T_eq (t : ℕ) : (T (w (t-1)) : Z) = winCC w t := by
  have hu : root (w (t-1)) ≤ 2049 := by rw [← root_val]; exact (ZMod.val_lt _).le
  rw [T,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_sub hu,← root_val,
    ZMod.natCast_zmod_val,winCC]
  push_cast
  rw [show (2049:Z) = 0 by decide]
  ring

theorem kid_test (t : ℕ) (y : Coord)
    (hy : y ∈ Date.pair (2*parentCC w t-2)) :
    (y.val == X (w (t-2)) (w (t-1)) || y.val == (X (w (t-2)) (w (t-1)) + 2)%2049) = true := by
  rw [← X_eq] at hy
  simp only [Date.pair,Finset.mem_insert,Finset.mem_singleton] at hy
  simp only [Bool.or_eq_true,beq_iff_eq]
  rcases hy with rfl | rfl
  · left
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2049))
  · right
    rw [← ZMod.val_natCast (n:=2049)]
    push_cast
    rfl

theorem flag_test (t : ℕ) (y : Coord)
    (hy : y ∈ window (winCC w t+1023) 4) :
    (y.val + 4098 - (T (w (t-1)) + 1023))%2049 < 4 := by
  rw [← T_eq] at hy
  obtain ⟨i,hi,he⟩ := mem_window.mp hy
  have lt : T (w (t-1)) < 2049 := Nat.mod_lt _ (by decide)
  rw [← ZMod.val_natCast (n:=2049),Nat.cast_sub (by omega)]
  push_cast
  rw [ZMod.natCast_zmod_val,← he,show (4098:Coord) = 0 by decide,show
    ((↑(T (w (t-1))) : Coord) + 1023 + i + 0 - (↑(T (w (t-1))) + 1023)) =
      (i:Coord) by ring, ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  exact hi


variable {u : Data} {p : Forest.FPar} (hrate : Rates u p) (ok : Valid u)

def Data.fee (v : Data) (w : ℕ → Bool) (t k i : ℕ) :=
  up (v.charge t (w (t-2)) (w (t-1)) (w t) i * k)
    (v.den t (w (t-1)) (w t) i * D^2)

include hrate ok in
theorem orphan_fee {t : ℕ} (lo : 8 ≤ t) (hi : t ≤ 45) (k : ℕ) (x : Coord) :
    Forest.orph p w t x * (1+Forest.bb p t) * (units k : ℝ) ≤
    (units (u.fee w t k x.val) : ℝ) := by
  have ho := orphan_bounds w hrate ok lo hi x
  have hv := ((hrate (t:=t) (by omega)).2 lo).2
  have hb := add_nonneg (zero_le_one : (0:ℝ) ≤ 1) (premiums p t).2
  have hk : (units k : ℝ) = (k:ℝ)/10^12 := by norm_num [units,G]
  rw [hk]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul ho.2 hv hb (ho.1.trans ho.2))
    (by positivity)).trans (numeric_orphan _ _ _ _ _ (den_pos u _ _ _ _))

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
