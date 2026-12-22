import Uniform2754CompleteFastSide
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

open _root_.Alias29.Radix (pack unpack recover atDegree)
open _root_.Alias29.CDF (Quad acc_eq)

/-- Indices of equal digit projections share a 12-bit multiplicity field. -/
structure Projection where
  size : ℕ
  indices : ℕ
  words : ℕ

namespace Projection

def index (P : Projection) (y : ℕ) := (P.indices >>> (12*y)) % 4096

def digits (P : Projection) (i : ℕ) : Quad :=
  fun a => (P.words >>> (16*i+4*a.val)) % 16

def histogram (P : Projection) (n : ℕ) :=
  _root_.Alias29.CDF.acc (fun y => 4096 ^ (P.index y)) n

def count (P : Projection) (n i : ℕ) :=
  (P.histogram n >>> (12*i)) % 4096

def Covers (P : Projection) (j : Fin 11) (D : Finset (Fin 4)) :=
  ∀ y : RankDraw j, P.index y.val < P.size ∧
    ∀ a, P.digits (P.index y.val) a = ceilingDigits j D y a

theorem regroup (P : Projection) (j : Fin 11) (D : Finset (Fin 4)) (h : P.Covers j D)
    (F : Quad → ℕ) :
    (∑ y : RankDraw j, F (ceilingDigits j D y)) =
      _root_.Alias29.CDF.acc (fun i => P.count (Paths.radix j.val) i * F (P.digits i)) P.size := by
  let e := fun y : RankDraw j => P.index y.val
  have inside : ∀ y ∈ univ, e y ∈ range P.size := fun y _ => mem_range.mpr (h y).1
  have hist : P.histogram (Paths.radix j.val) = pack 4096 (fun _ => 1) e := by
    rw [histogram,acc_eq,←Fin.sum_univ_eq_sum_range]; simp [pack,e,RankDraw]
  have small : (∑ _y : RankDraw j, (1 : ℕ)) < 4096 := by
    simp only [RankDraw,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    exact lt_of_le_of_lt (Paths.limits _).2 (by decide)
  have field (x i : ℕ) : (x >>> (12*i)) % 4096 = unpack 4096 x i := by
    rw [Nat.shiftRight_eq_div_pow,pow_mul]
    induction i generalizing x with
    | zero => simp [unpack]
    | succ i ih => rw [unpack,← ih,Nat.div_div_eq_div_mul,pow_succ']; rfl
  rw [←sum_fiberwise_of_maps_to inside,acc_eq]
  refine sum_congr rfl fun i hi => ?_
  rw [count,field,hist,_root_.Alias29.Radix.recover 4096 (fun _ => 1) e P.size (fun y => (h y).1) small i (mem_range.mp hi),
    atDegree,sum_mul]
  refine sum_congr rfl fun y hy => ?_
  rw [one_mul,← (mem_filter.mp hy).2]
  exact congrArg F (funext (h y).2).symm

#print axioms regroup

end Projection

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
