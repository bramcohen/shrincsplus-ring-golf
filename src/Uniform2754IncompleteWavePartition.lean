import Uniform2754IncompleteWaveProduct
import Uniform2754IncompleteWaveDepart
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteBlockFold

def orders (s : Cut) : ℚ≥0 := (s.a.factorial : ℚ≥0) * s.u.factorial * s.c.factorial

theorem partitionFactor (s : Cut) (v f e x y : ℕ)
    (ha : s.a = v + e) (hu : f+x ≤ s.u)
    (hy : (s.u-f-x).factorial * s.c.factorial = y.factorial) :
    (s.a.choose e : ℚ≥0) * (s.u.choose f : ℚ≥0) * ((s.u-f).choose x : ℚ≥0) *
      (v.factorial * (e.factorial : ℚ≥0) * f.factorial * x.factorial * y.factorial) =
    orders s := by
  have A := chooseOrder (show e ≤ s.a by omega)
  rw [show s.a-e = v by omega] at A
  have B := chooseOrder (show f ≤ s.u by omega)
  have C := chooseOrder (show x ≤ s.u-f by omega)
  rw [←hy,Nat.cast_mul,orders]
  conv_rhs => rw [←A,←B,←C]
  ring

theorem partitionSum (s : Cut) (S U : Finset (Fin n)) (hs : S.card = s.a) (hu : U.card = s.u)
    (v f e x y : ℕ) (ha : s.a = v + e) (hf : f+x ≤ s.u)
    (hy : (s.u-f-x).factorial * s.c.factorial = y.factorial)
    (P : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℚ≥0) (L : ℚ≥0)
    (price : ∀ E ∈ S.powersetCard e, ∀ F ∈ U.powersetCard f, ∀ X ∈ (U \ F).powersetCard x,
      P E F X ≤ (v.factorial * (e.factorial : ℚ≥0) * f.factorial * x.factorial * y.factorial) * L) :
    (∑ E ∈ S.powersetCard e, ∑ F ∈ U.powersetCard f, ∑ X ∈ (U \ F).powersetCard x,
      P E F X) ≤ orders s * L := by
  let W : ℚ≥0 := v.factorial * (e.factorial : ℚ≥0) * f.factorial * x.factorial * y.factorial
  rw [←partitionFactor s v f e x y ha hf hy]
  change _ ≤ _ * W * L
  simp only [mul_assoc]
  rw [←hs,←hu,←card_powersetCard,←card_powersetCard,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun E hE => ?_
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun F hF => ?_
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hF
  rw [←size,←card_sdiff_of_subset sub,←card_powersetCard,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum (price E hE F hF)

#print axioms partitionSum
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
