import Uniform2754ChainBinsShape
import Uniform2754ChainBinsTransform
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory Uniform2754.ChainMask
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

def term (u b : ℕ) (t : Quad) (k m : ℕ) (R : ℤ) :=
  Uniform2754.ChainMask.weight (Paths.cap b) (Paths.vec b) id t *
  ((component u b .center false t:ℤ) + R * component u b .center true t)^k *
  ((component u b .free false t:ℤ) + R * component u b .free true t)^m

def signed (u b k m : ℕ) (R : ℤ) :=
  ∑ t ∈ _root_.Alias29.Transform.box (top (Paths.cap b)), term u b t k m R

theorem histSigned (u b k m : ℕ) (R : ℤ) :
    (∑ i ∈ range (k+m+1), (hist u b k m i:ℤ)*R^i) = signed u b k m R := by
  have e := groupedHist u b (@sortKind k m) (R:ℚ)
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.prod_sum_type,sortKind,prod_const,
    card_univ] at e
  apply Int.cast_injective (α:=ℚ)
  simp only [hist,signed,term,Int.cast_sum,Int.cast_mul,Int.cast_add,Int.cast_pow,
    Int.cast_natCast,mul_assoc]
  exact e

theorem templateSigned (j k m : ℕ) :
    (∑ i ∈ range (k+m+1), (template j k m i:ℤ)*(2^256:ℤ)^i) =
      signed (rowWidth j) (rowBlock j) k m (2^256) := histSigned .. 
#print axioms templateSigned
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
