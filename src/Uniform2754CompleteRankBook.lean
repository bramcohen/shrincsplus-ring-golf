import Uniform2754CompleteMomentField
import Uniform2754CompleteExactMasks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

open _root_.Alias29.Radix

abbrev RankBook := ℕ → Mask → ℕ

def totalMask (A : RankBook) (D : Finset (Fin 4)) (i : ℕ) :=
  ∑ m ∈ above D, A i m

structure RankProof (j : Fin 11) (u v R : ℕ) (A : RankBook) : Prop where
  total : ∀ D, packedMoment j D u v 1 < R
  small : ∀ D, ∀ i < u+v+1, totalMask A D i < R
  packed : ∀ D, (∑ m ∈ above D, _root_.Alias29.Radix.encode R (u+v+1) (fun i => A i m)) = packedMoment j D u v R

theorem RankProof.value {j : Fin 11} {u v R : ℕ} {A : RankBook} (h : RankProof j u v R A)
    (D : Finset (Fin 4)) (i : ℕ) (hi : i ≤ u+v) :
    totalMask A D i = rankCount j D u v i := by
  have hp : _root_.Alias29.Radix.encode R (u+v+1) (totalMask A D) = packedMoment j D u v R := by
    rw [← h.packed D]
    simp only [_root_.Alias29.Radix.encode,totalMask,sum_mul]
    rw [sum_comm]
  have hr := h.total D
  have e := extract R (by omega) _ _ (h.small D) i (by omega)
  rw [hp] at e
  have atPower (a n : ℕ) : unpack R a n = a / R^n % R := by
    induction n generalizing a with
    | zero => simp [unpack]
    | succ n ih => rw [unpack,ih,Nat.div_div_eq_div_mul,pow_succ']
  rw [atPower,momentField j D u v i R hr hi] at e
  exact e.symm

theorem bookedRank {R : ℕ} {A : RankBook} (h : d/4 < 11)
    (book : RankProof ⟨d/4,h⟩ σ.1 σ.2.1 R A)
    (sz : σ.1+σ.2.1 ≤ n) (ok : shapeValid σ) (m : Mask) (hm : m ∈ masks) :
    (rankPoly n d σ m).value =
      (A σ.2.2.1 m : ℚ) / rankScale ⟨d/4,h⟩ σ.1 σ.2.1 := by
  refine invertMasks (fun m => (rankPoly n d σ m).value)
    (fun m => (A σ.2.2.1 m : ℚ) / rankScale ⟨d/4,h⟩ σ.1 σ.2.1) ?_ m hm
  intro D
  rw [rankMoment n d h D σ sz,moment_eq,← book.value D _ ok.1,totalMask,Nat.cast_sum,sum_div]

#print axioms bookedRank

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
