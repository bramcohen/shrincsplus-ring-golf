import Uniform2754HighSourceOrderedEventOrdForestGamma

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option Elab.async false

/- Check each date separately to release kernel caches between sweeps. -/
private theorem cap11 (h : Bool) : gammaN h 11 ≤ limit h 11 := by
  cases h <;> decide +kernel
private theorem cap12 (h : Bool) : gammaN h 12 ≤ limit h 12 := by
  cases h <;> decide +kernel
private theorem cap13 (h : Bool) : gammaN h 13 ≤ limit h 13 := by
  cases h <;> decide +kernel
private theorem cap14 (h : Bool) : gammaN h 14 ≤ limit h 14 := by
  cases h <;> decide +kernel
private theorem cap15 (h : Bool) : gammaN h 15 ≤ limit h 15 := by
  cases h <;> decide +kernel
private theorem cap16 (h : Bool) : gammaN h 16 ≤ limit h 16 := by
  cases h <;> decide +kernel
private theorem cap17 (h : Bool) : gammaN h 17 ≤ limit h 17 := by
  cases h <;> decide +kernel
private theorem cap18 (h : Bool) : gammaN h 18 ≤ limit h 18 := by
  cases h <;> decide +kernel
private theorem cap19 (h : Bool) : gammaN h 19 ≤ limit h 19 := by
  cases h <;> decide +kernel
private theorem cap20 (h : Bool) : gammaN h 20 ≤ limit h 20 := by
  cases h <;> decide +kernel
private theorem cap21 (h : Bool) : gammaN h 21 ≤ limit h 21 := by
  cases h <;> decide +kernel
private theorem cap22 (h : Bool) : gammaN h 22 ≤ limit h 22 := by
  cases h <;> decide +kernel
private theorem cap23 (h : Bool) : gammaN h 23 ≤ limit h 23 := by
  cases h <;> decide +kernel
private theorem cap24 (h : Bool) : gammaN h 24 ≤ limit h 24 := by
  cases h <;> decide +kernel
private theorem cap25 (h : Bool) : gammaN h 25 ≤ limit h 25 := by
  cases h <;> decide +kernel
private theorem cap26 (h : Bool) : gammaN h 26 ≤ limit h 26 := by
  cases h <;> decide +kernel
private theorem cap27 (h : Bool) : gammaN h 27 ≤ limit h 27 := by
  cases h <;> decide +kernel
private theorem cap28 (h : Bool) : gammaN h 28 ≤ limit h 28 := by
  cases h <;> decide +kernel
private theorem cap29 (h : Bool) : gammaN h 29 ≤ limit h 29 := by
  cases h <;> decide +kernel
private theorem cap30 (h : Bool) : gammaN h 30 ≤ limit h 30 := by
  cases h <;> decide +kernel
private theorem cap31 (h : Bool) : gammaN h 31 ≤ limit h 31 := by
  cases h <;> decide +kernel
private theorem cap32 (h : Bool) : gammaN h 32 ≤ limit h 32 := by
  cases h <;> decide +kernel
private theorem cap33 (h : Bool) : gammaN h 33 ≤ limit h 33 := by
  cases h <;> decide +kernel
private theorem cap34 (h : Bool) : gammaN h 34 ≤ limit h 34 := by
  cases h <;> decide +kernel
private theorem cap35 (h : Bool) : gammaN h 35 ≤ limit h 35 := by
  cases h <;> decide +kernel
private theorem cap36 (h : Bool) : gammaN h 36 ≤ limit h 36 := by
  cases h <;> decide +kernel
private theorem cap37 (h : Bool) : gammaN h 37 ≤ limit h 37 := by
  cases h <;> decide +kernel
private theorem cap38 (h : Bool) : gammaN h 38 ≤ limit h 38 := by
  cases h <;> decide +kernel
private theorem cap39 (h : Bool) : gammaN h 39 ≤ limit h 39 := by
  cases h <;> decide +kernel
private theorem cap40 (h : Bool) : gammaN h 40 ≤ limit h 40 := by
  cases h <;> decide +kernel
private theorem cap41 (h : Bool) : gammaN h 41 ≤ limit h 41 := by
  cases h <;> decide +kernel

theorem gammaN_le (h : Bool) (t : Nat) (lo : 11 ≤ t) (hi : t ≤ 41) :
    gammaN h t ≤ limit h t := by
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => omega
  | 11 => exact cap11 h
  | 12 => exact cap12 h
  | 13 => exact cap13 h
  | 14 => exact cap14 h
  | 15 => exact cap15 h
  | 16 => exact cap16 h
  | 17 => exact cap17 h
  | 18 => exact cap18 h
  | 19 => exact cap19 h
  | 20 => exact cap20 h
  | 21 => exact cap21 h
  | 22 => exact cap22 h
  | 23 => exact cap23 h
  | 24 => exact cap24 h
  | 25 => exact cap25 h
  | 26 => exact cap26 h
  | 27 => exact cap27 h
  | 28 => exact cap28 h
  | 29 => exact cap29 h
  | 30 => exact cap30 h
  | 31 => exact cap31 h
  | 32 => exact cap32 h
  | 33 => exact cap33 h
  | 34 => exact cap34 h
  | 35 => exact cap35 h
  | 36 => exact cap36 h
  | 37 => exact cap37 h
  | 38 => exact cap38 h
  | 39 => exact cap39 h
  | 40 => exact cap40 h
  | 41 => exact cap41 h
  | _+42 => omega

theorem gammaProd_bound (h : Bool) :
    gammaProd h 31 * 100000 ≤ gammaCap h * G^31 := by
  have aux (n : Nat) (hn : n ≤ 31) : gammaProd h n ≤ limitProd h n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      rw [gammaProd, limitProd]
      exact Nat.mul_le_mul (ih (by omega)) (gammaN_le h (11+n) (by omega) (by omega))
  refine Nat.le_trans (Nat.mul_le_mul_right 100000 (aux 31 (Nat.le_refl _))) ?_
  cases h <;> decide +kernel

#print axioms gammaProd_bound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
