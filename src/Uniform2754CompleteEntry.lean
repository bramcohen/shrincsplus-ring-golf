import Uniform2754CompleteRawBridge
import Uniform2754CompleteRankEval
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

namespace RawBridge
open _root_.Uniform2754.RankRaw

theorem count_lt (P : Book) (hp : P.size < 4096) (u v : ℕ) :
    calculate P u v 1 < _root_.Uniform2754.RankRaw.base u v := by
  have r (i : ℕ) (c s : Bool) : rates P.tape i c s < 2097152 := Nat.mod_lt _ (by decide)
  have small (i : ℕ) (c : Bool) :
      rates P.tape i c false + rates P.tape i c true * 1 ≤ 2^22 := by
    have := r i c false
    have := r i c true
    omega
  rw [calculate,Paths.accFast,_root_.Alias29.CDF.acc_eq]
  refine lt_of_le_of_lt (sum_le_sum (fun i _ => Nat.mul_le_mul
    (Nat.le_of_lt (show _root_.Uniform2754.RankRaw.amount P.tape i < 4096 from Nat.mod_lt _ (by decide)))
    (Nat.mul_le_mul (Nat.pow_le_pow_left (small i true) u)
      (Nat.pow_le_pow_left (small i false) v)))) ?_
  rw [sum_const,card_range,smul_eq_mul,←pow_add,←pow_mul,
    _root_.Uniform2754.RankRaw.base,pow_add]
  rw [← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

theorem entry_eq {P : Book} {j : Fin 11} {m : ℕ}
    (h : Covers P j.val m) (t : Matches P j.val) (sz : P.size < 4096)
    (u v i : ℕ) (hi : i ≤ u+v) :
    entry P u v i = rankCount j (subset m) u v i := by
  have s := count_lt P sz u v
  rw [packed_eq (j:=j) h t] at s
  rw [_root_.Uniform2754.RankRaw.entry,packed_eq (j:=j) h t,momentField _ _ _ _ _ _ s hi]

#print axioms entry_eq

end RawBridge

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
