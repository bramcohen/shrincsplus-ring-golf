import PairCompute
import PairPackedCheck
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
open ShrincsGolfCandidate.CodeW Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem unitCast (j : ℕ) : (unitAt j : ℚ) = basis j := by
  rw [unitAt,Nat.shiftLeft_eq,one_mul,pow_mul,basis,radix,Nat.cast_pow]
  norm_num

theorem twoCast (m n : Mask) (t u : Word) :
    sign m * sign n * (twoCodes (code m t) (code n u) : ℚ) = row basis m n t u := by
  simp only [twoCodes,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,unitCast,fastEq,row]
  ring

theorem codedSum (m : Mask) (f : Triple → ℕ) :
    (((coded m).map fun p => p.1 * f p.2).sum : ℕ) =
      (wr.map fun p => p.2 * f (code m p.1)).sum := by
  simp [coded,List.map_map,Function.comp_def]

theorem castWeighted (f : Word → ℕ) :
    (((wr.map fun p => p.2 * f p.1).sum : ℕ) : ℚ) =
      ∑ x : Rank, (f (digitsOf 14 x.val) : ℚ) := by
  rw [ranksWeighted (fun h => (f h : ℚ))]
  unfold weighted
  induction wr with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,ih]

theorem blockLaw (m n : Mask) :
    sign m * sign n * (block m n : ℚ) =
    ∑ x : Rank, ∑ y : Rank, row basis m n (digitsOf 14 x.val) (digitsOf 14 y.val) := by
  unfold block
  rw [codedSum m (fun x => ((coded n).map fun q => q.1 * twoCodes x q.2).sum)]
  rw [castWeighted (fun t => ((coded n).map fun q => q.1 * twoCodes (code m t) q.2).sum),mul_sum]
  apply sum_congr rfl
  intro x _
  rw [codedSum n (twoCodes (code m (digitsOf 14 x.val))),
      castWeighted (fun u => twoCodes (code m (digitsOf 14 x.val)) (code n u)),mul_sum]
  exact sum_congr rfl fun _ _ => twoCast _ _ _ _

theorem groupedBlocks :
    groupedTotal basis = ∑ m : Mask, ∑ n : Mask, sign m * sign n * (block m n : ℚ) := by
  unfold groupedTotal
  simp_rw [←ranksWeighted,blockLaw]
  exact sum_congr rfl fun m _ => sum_comm

#print axioms groupedBlocks
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
