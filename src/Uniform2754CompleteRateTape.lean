import Uniform2754CompleteRankProjection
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

namespace Projection

def amount (T i : ℕ) := (T >>> (96*i)) % 4096

def readRates (T i : ℕ) (c s : Bool) :=
  (T >>> (96*i+12+(if c then 0 else 42)+(if s then 21 else 0))) % 2097152

def Matches (P : Projection) (j : Fin 11) (T : ℕ) :=
  ∀ i < P.size, amount T i = P.count (Paths.radix j.val) i ∧
    ∀ c s, readRates T i c s = fastSide j.val (P.digits i) c s

def calculate (T l u v R : ℕ) :=
  _root_.Alias29.CDF.acc (fun i => amount T i * pairAt (readRates T i) u v R) l

theorem calculate_eq {P : Projection} {j : Fin 11} {D : Finset (Fin 4)} {T : ℕ}
    (cover : P.Covers j D) (matchT : P.Matches j T) (u v R : ℕ) :
    calculate T P.size u v R = packedMoment j D u v R := by
  simp only [packedMoment,←fastSide_eq]
  rw [P.regroup j D cover (fun a => pairAt (fastSide j.val a) u v R),calculate,
    _root_.Alias29.CDF.acc_eq,_root_.Alias29.CDF.acc_eq]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨m,a⟩ := matchT i (mem_range.mp hi)
  rw [m,funext (fun c => funext (a c))]

#print axioms calculate_eq

end Projection

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
