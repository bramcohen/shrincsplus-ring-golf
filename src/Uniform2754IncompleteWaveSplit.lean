import Uniform2754IncompleteWaveProduct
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
open _root_.Uniform2754.IncompleteSlots (SPoly maskPoly)

theorem splitLe (P : SPoly) (Q : ℕ → SPoly) (E F : Finset (Fin n)) (l : ℕ) :
    (∑ X ∈ E.powerset, ∑ Y ∈ F.powerset, ∑ r ∈ range (l+1),
      labeled P X.card Y.card r *
        labeled (Q (X.card+Y.card)) (E \ X).card (F \ Y).card (l-r)) ≤
      labeled (combine P Q) E.card F.card l := by
  refine le_trans ?_ (combineLe P Q E.card F.card l)
  rw [sum_powerset]
  apply sum_le_sum
  intro i _
  simp_rw [sum_powerset F]
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  rw [sum_comm (s:=E.powersetCard i)]
  let f := fun r => labeled P i k r * labeled (Q (i+k)) (E.card-i) (F.card-k) (l-r)
  have eq (Y : Finset (Fin n)) (hy : Y ∈ F.powersetCard k)
      (X : Finset (Fin n)) (hx : X ∈ E.powersetCard i) :
      (∑ r ∈ range (l+1), labeled P X.card Y.card r *
          labeled (Q (X.card+Y.card)) (E \ X).card (F \ Y).card (l-r)) =
        ∑ r ∈ range (l+1), f r := by
    obtain ⟨a,b⟩ := mem_powersetCard.mp hx
    obtain ⟨c,d⟩ := mem_powersetCard.mp hy
    rw [card_sdiff_of_subset a,card_sdiff_of_subset c,b,d]
  rw [sum_congr rfl (fun Y hy => sum_congr rfl (eq Y hy))]
  simp only [sum_const,nsmul_eq_mul,card_powersetCard,mul_sum]
  apply sum_le_sum
  intro r _
  unfold f
  exact le_of_eq (by ring)

theorem splitMask (S : ℕ → ℕ → SPoly) (i a l : ℕ) (rest : List ℕ)
    (E F : Finset (Fin n)) :
    (∑ X ∈ E.powerset, ∑ Y ∈ F.powerset, ∑ r ∈ range (l+1),
      labeled (maskPoly S rest a) X.card Y.card r *
        labeled (S i (a+(X.card+Y.card))) (E \ X).card (F \ Y).card (l-r)) ≤
      labeled (maskPoly S (i::rest) a) E.card F.card l :=
  splitLe (maskPoly S rest a) (fun j => S i (a+j)) E F l

#print axioms splitMask
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
