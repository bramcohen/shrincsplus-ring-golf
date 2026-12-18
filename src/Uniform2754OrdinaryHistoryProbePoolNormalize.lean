import Uniform2754OrdinaryHistoryProbePoolSieve
import Uniform2754OrdinaryHistoryProbePoolDirections
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance poolNormProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type}

def guardMoment (w : Path) (ranks : Ranks J) (B : Finset Probe)
    (U : Rim.Span) (n k : ℕ) :=
  ((base w ranks B:ℚ)/1020)^n * (((Rim.five ranks w U B:ℚ)/1020)/256)^k

theorem guardAverage (target : PhysicalRanks.Column → Path)
    (rho : PhysicalRanks.Column → Ranks J)
    (a : ∀ c,(target c).dir 44=c.1)
    (b : ∀ c,(target c).dir 45=c.2.1)
    (goal : ∀ c,(rho c).last=PhysicalRanks.word c.2.2.1)
    (hc : ∀ c d,(rho c).column d=PhysicalRanks.word d.2.2.1)
    (U : Rim.Span) (n k : ℕ) (size : n+k ≤ 78) :
    (∑ c,∑ B ∈ guardSet.powerset,(-1:ℚ)^B.card *
      guardMoment (target c) (rho c) B U n k)/1020 =
    RimArithmetic.normalized 1020 RimArithmetic.guards (cut U) n k := by
  have iden : (1020:ℚ)^79 = 1020^(78-n-k)*1020^n*1020^k*1020 := by
    rw [←pow_add,←pow_add,←pow_succ,show 78-n-k+n+k+1=79 by omega]
  have e : cut U=cutOf U := rfl
  rw [RimArithmetic.normalized,e,RimArithmetic.guards_eq_sieve,
    ←guardTotal target rho a b goal hc U n k]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_sum,Int.cast_neg,Int.cast_one,
    Nat.cast_ofNat,guardValue,Int.cast_natCast]
  rw [iden,sum_mul,sum_div,sum_div]
  apply sum_congr rfl
  intro c _
  rw [sum_mul,sum_div,sum_div]
  apply sum_congr rfl
  intro B _
  simp only [guardMoment,div_pow]
  field_simp
#print axioms guardAverage
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
