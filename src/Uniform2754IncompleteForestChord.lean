import Uniform2754IncompleteChords
import Uniform2754IncompletePrefixReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Forest

structure Between (d n : ℕ) (x y z : ℚ) : Prop where
  left : 0 ≤ x
  low : 0 ≤ y
  high : 0 ≤ z
  bound : x ^ d ≤ y ^ (d-n) * z ^ n

variable {d n : ℕ} {x y z a b c : ℚ}

theorem Between.mul (h : Between d n x y z) (g : Between d n a b c) :
    Between d n (x*a) (y*b) (z*c) := by
  refine ⟨mul_nonneg h.left g.left,mul_nonneg h.low g.low,mul_nonneg h.high g.high,?_⟩
  rw [mul_pow,mul_pow,mul_pow,mul_mul_mul_comm (y^(d-n))]
  exact mul_le_mul h.bound g.bound (pow_nonneg g.left _)
    (mul_nonneg (pow_nonneg h.low _) (pow_nonneg h.high _))

theorem Between.sum {ι : Type} (s : Finset ι) (x y z : ι → ℚ) (hd : n < d)
    (h : ∀ i ∈ s, Between d n (x i) (y i) (z i)) :
    Between d n (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, z i) := by
  refine ⟨sum_nonneg fun i hi => (h i hi).left,sum_nonneg fun i hi => (h i hi).low,
    sum_nonneg fun i hi => (h i hi).high,?_⟩
  rw [←sum_attach,←sum_attach s y,←sum_attach s z]
  let X : ↥s → ℚ≥0 := fun i => ⟨x i.val,(h i i.property).left⟩
  let Y : ↥s → ℚ≥0 := fun i => ⟨y i.val,(h i i.property).low⟩
  let Z : ↥s → ℚ≥0 := fun i => ⟨z i.val,(h i i.property).high⟩
  have e := powerSum s.attach X Y Z hd (fun i _ => (h i i.property).bound)
  have bound := NNRat.coe_le_coe.mpr e
  rw [NNRat.cast_pow,NNRat.cast_mul,NNRat.cast_pow,NNRat.cast_pow] at bound
  have castSum (f : ↥s → ℚ≥0) :
      ((∑ i ∈ s.attach, f i : ℚ≥0) : ℚ) = ∑ i ∈ s.attach, (f i : ℚ) :=
    map_sum (NNRat.castHom ℚ) f s.attach
  erw [castSum X,castSum Y,castSum Z] at bound
  exact bound

theorem Between.add (h : Between d n x y z) (g : Between d n a b c) (hd : n < d) :
    Between d n (x+a) (y+b) (z+c) := by
  have e := Between.sum (range 2) (fun i => if i = 0 then x else a)
    (fun i => if i = 0 then y else b) (fun i => if i = 0 then z else c) hd
    (by intro i _; split <;> assumption)
  simpa [sum_range_succ] using e

#print axioms Between.add
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
