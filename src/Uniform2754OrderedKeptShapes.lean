import Uniform2754OrderedKeptRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
open Contacts Finset Batch Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open _root_.Uniform2754.PriceBridge.OrderedReserve (Schedule discard)

variable (S : Schedule) (k : Fin 3) (n j : ℕ) (m : Fin 9)

def shapeSum :=
  ∑ g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span j) (m.val+3),
    avg (fun y => shapePrice S k n j m y g)

theorem avg_sum {A B : Type} [Fintype A] (s : Finset B) (f : A → B → ℚ) :
    (∑ b ∈ s, avg (fun a => f a b)) = avg (fun a => ∑ b ∈ s, f a b) := by
  unfold avg
  rw [sum_comm (s:=univ),sum_div]

theorem reviewed_of_shapes (hs : symmetric S) (R : ℚ) (bound : shapeSum S k n j m ≤ R) :
    Reviewed k n j m (_root_.Uniform2754.PriceBridge.OrderedReserve.discard S k n j m) R := by
  unfold Reviewed AverageBound Fits
  have hn : 0 < population n := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  rw [←div_le_iff₀ (Nat.cast_pos.mpr hn),←mean_eq]
  refine le_trans ?_ bound
  unfold shapeSum
  rw [avg_sum _ (shapePrice S k n j m)]
  apply avgMono
  intro y
  unfold retained denominator
  rw [←probability_count]
  refine bucketUnion _ _ (fun g b => ∃ f, fixedKept S k n j m y g f b) _ ?_
    (fun g _ => per_shape S k n j m y g hs)
  rintro b ⟨⟨g,hg,f,hf⟩,h⟩
  exact ⟨g,hg,f,hf,h⟩

#print axioms reviewed_of_shapes
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
