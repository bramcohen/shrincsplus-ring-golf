import Uniform2754RimArithmeticDefRank

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

theorem weighted_bound (g : Word × ℕ → ℕ) (m : ℕ) (h : ∀ v, g v ≤ v.2*m) :
    (words.map g).sum ≤ 2025*m := by
  rw [←rankTotals.2]
  generalize words = L
  induction L with
  | nil => simp
  | cons v L ih =>
    simp only [List.map_cons,List.sum_cons,add_mul]
    exact Nat.add_le_add (h v) ih

theorem lose_bound (i : ℕ) (p : Pattern) (t : Word) : lose i p t ≤ 2025 := by
  unfold lose
  apply weighted_bound _ 1
  intro v
  split <;> simp

theorem depart_bound (i : ℕ) (p : Pattern) (t v : Word) :
    depart i p t v ≤ 2^p.length := by
  induction p generalizing i with
  | nil => simp [depart]
  | cons s p ih =>
    rw [depart,List.length_cons,pow_succ]
    have := ih (i+1)
    split
    · omega
    split <;> omega

theorem exits_bound (i : ℕ) (p : Pattern) (t : Word) : exits i p t ≤ 2025 * 2^p.length := by
  unfold exits
  apply weighted_bound
  intro v
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (depart_bound _ _ _ _)

theorem xy_bound (i : ℕ) (p : Pattern) (t : Word) (hp : i+p.length ≤ 4) :
    x i p t + y i p t ≤ 81000 * p.length := by
  induction p generalizing i with
  | nil => simp [x,y]
  | cons s p ih =>
    rw [List.length_cons] at hp
    have ht := ih (i+1) (by omega)
    have e : 2^i * exits (i+1) p t ≤ 16200 := by
      refine le_trans (Nat.mul_le_mul_left _ (exits_bound _ _ _)) ?_
      rw [mul_left_comm,←pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show i+p.length ≤ 3 by omega))
    have f : 2^i * lose (i+1) p t ≤ 16200 := by
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show i ≤ 3 by omega)) (lose_bound _ _ _)
    have h := lose_bound i [s] t
    rw [x,y,List.length_cons]
    split_ifs <;> omega

theorem atom_bound (p : Pattern) (t : Word) (hp : p.length = 4) :
    a p t + b p t ≤ 2^19 ∧ x 0 p t + y 0 p t ≤ 2^19 := by
  have e := exits_bound 0 p t
  have h := lose_bound 0 p t
  have j := xy_bound 0 p t (by omega)
  rw [hp] at e j
  unfold a b
  omega

theorem packed_bound (p : Pattern) (c f : ℕ) (hp : p.length = 4) (hc : c+f ≤ 78) :
    (words.map fun z => z.2 * (a p z.1 + b p z.1)^c * (x 0 p z.1 + y 0 p z.1)^f).sum
      < 2^1536 := by
  apply lt_of_le_of_lt (weighted_bound _ ((2^19)^(c+f)) _)
  · refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide : 0 < 2^19) hc)) ?_
    decide +kernel
  intro v
  rw [mul_assoc,pow_add]
  have e := atom_bound p v.1 hp
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left e.1 c)
    (Nat.pow_le_pow_left e.2 f))

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
