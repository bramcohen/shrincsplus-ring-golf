import PairBlockLaw
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
open ShrincsGolfCandidate.CodeW Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

theorem fastSwap (k : Fin 3) (x y : Triple) : fast k x y = fast k y x := by
  have e (u v : ℕ) : dot u v = dot v u := by rw [dot,dot,Nat.and_comm]
  unfold fast
  split_ifs <;> simp only [e] <;> ac_rfl

theorem rowSwap (m n : Mask) (t u : Word) :
    row basis m n t u = row basis n m u t := by
  have e (k : Fin 3) : jointCount k m n t u = jointCount k n m u t := by
    rw [←fastEq,←fastEq,fastSwap]
  simp only [row,e,mul_comm (sign m) (sign n)]

theorem swapped (m n : Mask) : block m n = block n m := by
  have nz (a : Mask) : sign a ≠ 0 := by
    unfold sign
    split_ifs <;> norm_num
  apply Nat.cast_injective (R := ℚ)
  apply mul_left_cancel₀ (mul_ne_zero (nz m) (nz n))
  rw [blockLaw,mul_comm (sign m),blockLaw,sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => rowSwap _ _ _ _

def columnNat (xs : List (ℕ × ℕ)) := (xs.map fun p => p.1 * unitAt p.2).sum
theorem columnNatCast (xs : List (ℕ × ℕ)) : (columnNat xs : ℚ) = column basis xs := by
  unfold columnNat column
  induction xs with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,unitCast,ih]

def parity (m : Mask) : ℤ :=
  (if m.1 then -1 else 1) * (if m.2.1 then -1 else 1) * (if m.2.2 then -1 else 1)
theorem parityCast (m : Mask) : (parity m : ℚ) = sign m := by
  unfold parity sign
  split_ifs <;> norm_num

def totalInt (f : Mask → Mask → ℕ) : ℤ :=
  ∑ m, ∑ n, parity m * parity n * (f m n : ℤ)

theorem equivalent (f : Mask → Mask → ℕ) (e : ∀ m n, block m n = f m n)
    (h : totalInt f = (columnNat positive : ℤ) - columnNat negative) : Packed := by
  unfold Packed
  rw [groupedBlocks]
  have hh := congrArg (fun x : ℤ => (x : ℚ)) h
  simp only [totalInt,Int.cast_sum,Int.cast_mul,parityCast,Int.cast_natCast,Int.cast_sub,columnNatCast] at hh
  simp_rw [e]
  exact hh

#print axioms equivalent
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
