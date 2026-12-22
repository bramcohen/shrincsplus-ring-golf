import Uniform2754CompleteFoldPack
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

def rankCount (j : Fin 11) (D : Finset (Fin 4)) (u v i : ℕ) :=
  ∑ y : RankDraw j, pairNat (sideNum j D y) u v (atCount i)

def rankScale (j : Fin 11) (u v : ℕ) :=
  sideDen j ^ (u+v) * Paths.radix j.val * v.factorial

theorem moment_eq (j : Fin 11) (D : Finset (Fin 4)) (σ : CarrierAccept.Shape) :
    moment j D σ = (rankCount j D σ.1 σ.2.1 σ.2.2.1 : ℚ) /
      rankScale j σ.1 σ.2.1 := by
  simp only [moment,avg,pairNat_eq,←sum_div,RankDraw,Fintype.card_fin,rankCount,rankScale,
    Nat.cast_mul,Nat.cast_sum,Nat.cast_pow,div_div]

def packedMoment (j : Fin 11) (D : Finset (Fin 4)) (u v R : ℕ) :=
  ∑ y : RankDraw j, pairAt (sideNum j D y) u v R

theorem momentPack (j : Fin 11) (D : Finset (Fin 4)) (u v R : ℕ) :
    _root_.Alias29.Radix.encode R (u+v+1) (rankCount j D u v) = packedMoment j D u v R := by
  simp only [_root_.Alias29.Radix.encode,rankCount,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => pairPack ..

theorem momentField (j : Fin 11) (D : Finset (Fin 4)) (u v i R : ℕ)
    (hr : packedMoment j D u v 1 < R) (hi : i ≤ u+v) :
    packedMoment j D u v R / R^i % R = rankCount j D u v i := by
  rw [←momentPack] at hr ⊢
  simp only [_root_.Alias29.Radix.encode,one_pow,mul_one] at hr
  have e (a n : ℕ) : unpack R a n = a / R^n % R := by
    induction n generalizing a with
    | zero => simp [unpack]
    | succ n ih => rw [unpack,ih,Nat.div_div_eq_div_mul,pow_succ']
  rw [← e]
  apply extract R (by omega) _ _ _ i (by omega)
  intro k hk
  exact lt_of_le_of_lt (single_le_sum (f:=rankCount j D u v)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)) hr

#print axioms momentField

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
