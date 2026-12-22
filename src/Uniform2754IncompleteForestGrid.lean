import Uniform2754IncompleteGridValue
namespace Uniform2754.GridCalc
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open IncompleteRows (lowerNode upperNode)
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000

def forestCheck (r j : ℕ) :=
  let a := 2^j-1
  valid r (a^(r-1)) 1 && valid 8 (a^low r) 1 && valid 8 (a^high r) 1 &&
    chord r (root r (a^(r-1)) 1) (root 8 (a^low r) 1) (root 8 (a^high r) 1)

def forestPrice (n e j : ℕ) := Terminal.grid.up n (labelBase j ^ e)

theorem forest_eq {n e j : ℕ} (hn : 0 < n) (ok : valid n ((2^j-1)^e) 1 = true) :
    forestPrice n e j = amount (root n ((2^j-1)^e) 1) := by
  have eq : labelBase j = ((2^j-1 : ℕ) : ℚ≥0) := by
    apply NNRat.coe_injective
    change (2:ℚ)^j-1 = _
    rw [NNRat.cast_natCast,Nat.cast_sub (one_le_pow₀ (by decide) : 1 ≤ (2:ℕ)^j)]
    rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  rw [forestPrice,eq,←root_eq _ _ _ hn (by decide) ok,Nat.cast_one,div_one,Nat.cast_pow]

theorem forest_ok {r j : ℕ} (hr : 0 < r) (ok : forestCheck r j = true) :
    let l := lowerNode r
    let b := upperNode r
    let w := 8*(r-1)-r*l
    let m := r*(b-l)
    forestPrice r (r-1) j ^ m ≤ forestPrice 8 l j ^ (m-w) * forestPrice 8 b j ^ w := by
  simp only [forestCheck,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := ok
  dsimp only
  change valid 8 ((2^j-1)^lowerNode r) 1 = true at b
  change valid 8 ((2^j-1)^upperNode r) 1 = true at c
  rw [forest_eq hr a,forest_eq (by decide : 0 < 8) b,forest_eq (by decide : 0 < 8) c]
  exact amount_chord _ (root_pos _ _ _) (root_pos _ _ _) (root_pos _ _ _) d

#print axioms forest_ok
end
end Uniform2754.GridCalc
