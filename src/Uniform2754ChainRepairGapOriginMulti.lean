import Uniform2754ChainRepairGapOriginBits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {n u k : ℕ} {s : Summary}

def amountTwo (a : Fin (radix 0)) (x y : Bool) : ℕ :=
  (if x then 0 else 2040) +
      ((if y then 0 else 4 * cnt 0 (if x then Paths.vec 0 a 0 else 8) 8 8 8) +
      (2 * cnt 0 (if x then Paths.vec 0 a 0 else 8) (if y then Paths.vec 0 a 1 else 8) (Paths.vec 0 a 2) 8))

theorem countTwo (a : Fin (radix 0)) (x y : Bool) :
    rootNumerator 2 a (bits x y true true) = amountTwo a x y := by
  let t := testRank 0 a (fun i => decide (i.val ≤ 2) && bits x y true true i)
  have h : ∀ i, t i ≤ cap 0 + 1 := testBound _ _ _
  have h0 : ¬ cap 0 + 1 ≤ Paths.vec 0 a 0 := Nat.not_le.mpr (Nat.lt_succ_of_le (Paths.bounded 0 a 0))
  have h1 : ¬ cap 0 + 1 ≤ Paths.vec 0 a 1 := Nat.not_le.mpr (Nat.lt_succ_of_le (Paths.bounded 0 a 1))
  have h2 : ¬ cap 0 + 1 ≤ Paths.vec 0 a 2 := Nat.not_le.mpr (Nat.lt_succ_of_le (Paths.bounded 0 a 2))
  change 8 * oneCount 0 (.plain (.initial 0)) t +
      (4 * oneCount 0 (.plain (.initial 1)) t +
      (2 * oneCount 0 (.plain (.initial 2)) t +
      (0 * oneCount 0 (.plain (.initial 3)) t +
      (2 * oneCount 0 (.plain (.initial 4)) t +
      (0))))) = _
  simp only [zero_mul,zero_add,add_zero,oneFast 0 t h]
  change 8 * (if readily 0 t 0 then spanCount 0 t 0 0 else 0) +
      (4 * (if readily 0 t 1 then spanCount 0 t 0 1 else 0) +
      (2 * (if readily 0 t 2 then spanCount 0 t 0 2 else 0) +
      (2 * (if readily 0 t 4 then spanCount 0 t 0 4 else 0)))) = _
  have base : spanCount 0 t 0 0 = 255 := by exact RapidRank.rankBase 0
  have v1 : spanCount 0 t 0 1 =
      cnt 0 (if x then Paths.vec 0 a 0 else 8) 8 8 8 := by
    cases x <;> cases y <;> rfl
  have v4 : spanCount 0 t 0 4 =
      cnt 0 (if x then Paths.vec 0 a 0 else 8) (if y then Paths.vec 0 a 1 else 8) (Paths.vec 0 a 2) 8 := by
    cases x <;> cases y <;> rfl
  rw [base,v1,v4]
  cases x <;> cases y <;>
    simp [amountTwo,readily,t,testRank,bits,h0,h1,h2]


def amountThree (a : Fin (radix 0)) (x y z : Bool) : ℕ :=
  (if x then 0 else 2040) +
      ((if y then 0 else 4 * cnt 0 (if x then Paths.vec 0 a 0 else 8) 8 8 8) +
      ((if z then 0 else 2 * cnt 0 (if x then Paths.vec 0 a 0 else 8) (if y then Paths.vec 0 a 1 else 8) 8 8) +
      (1 * cnt 0 (if x then Paths.vec 0 a 0 else 8) (if y then Paths.vec 0 a 1 else 8) (if z then Paths.vec 0 a 2 else 8) (Paths.vec 0 a 3))))

theorem countThree (a : Fin (radix 0)) (x y z : Bool) :
    rootNumerator 3 a (bits x y z true) = amountThree a x y z := by
  let t := testRank 0 a (fun i => decide (i.val ≤ 3) && bits x y z true i)
  have h : ∀ i, t i ≤ cap 0 + 1 := testBound _ _ _
  have h0 : ¬ cap 0 + 1 ≤ Paths.vec 0 a 0 := Nat.not_le.mpr (Nat.lt_succ_of_le (Paths.bounded 0 a 0))
  have h1 : ¬ cap 0 + 1 ≤ Paths.vec 0 a 1 := Nat.not_le.mpr (Nat.lt_succ_of_le (Paths.bounded 0 a 1))
  have h2 : ¬ cap 0 + 1 ≤ Paths.vec 0 a 2 := Nat.not_le.mpr (Nat.lt_succ_of_le (Paths.bounded 0 a 2))
  have h3 : ¬ cap 0 + 1 ≤ Paths.vec 0 a 3 := Nat.not_le.mpr (Nat.lt_succ_of_le (Paths.bounded 0 a 3))
  change 8 * oneCount 0 (.plain (.initial 0)) t +
      (4 * oneCount 0 (.plain (.initial 1)) t +
      (2 * oneCount 0 (.plain (.initial 2)) t +
      (1 * oneCount 0 (.plain (.initial 3)) t +
      (1 * oneCount 0 (.plain (.initial 4)) t +
      (0))))) = _
  simp only [add_zero,oneFast 0 t h]
  change 8 * (if readily 0 t 0 then spanCount 0 t 0 0 else 0) +
      (4 * (if readily 0 t 1 then spanCount 0 t 0 1 else 0) +
      (2 * (if readily 0 t 2 then spanCount 0 t 0 2 else 0) +
      (1 * (if readily 0 t 3 then spanCount 0 t 0 3 else 0) +
      (1 * (if readily 0 t 4 then spanCount 0 t 0 4 else 0))))) = _
  have base : spanCount 0 t 0 0 = 255 := by exact RapidRank.rankBase 0
  have v1 : spanCount 0 t 0 1 =
      cnt 0 (if x then Paths.vec 0 a 0 else 8) 8 8 8 := by
    cases x <;> cases y <;> cases z <;> rfl
  have v2 : spanCount 0 t 0 2 =
      cnt 0 (if x then Paths.vec 0 a 0 else 8) (if y then Paths.vec 0 a 1 else 8) 8 8 := by
    cases x <;> cases y <;> cases z <;> rfl
  have v4 : spanCount 0 t 0 4 =
      cnt 0 (if x then Paths.vec 0 a 0 else 8) (if y then Paths.vec 0 a 1 else 8) (if z then Paths.vec 0 a 2 else 8) (Paths.vec 0 a 3) := by
    cases x <;> cases y <;> cases z <;> rfl
  rw [base,v1,v2,v4]
  cases x <;> cases y <;> cases z <;>
    simp [amountThree,readily,t,testRank,bits,h0,h1,h2,h3]

#print axioms countThree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
