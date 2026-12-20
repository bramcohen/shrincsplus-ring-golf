import Uniform2754IncompleteWaveCounts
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
open _root_.Uniform2754.IncompleteRows (Roots)
variable {u s : Finset (Fin n)} {I J : ℕ}

def share (R : Roots) (a I J : ℕ) (u L : Finset (Fin n)) : ℚ≥0 :=
  2^(I*a + J*(a-4)) * factor R u.card (4-a) (u ∩ L).card 0

theorem poolPrice (R : Roots) (a : ℕ) (sub : u ⊆ s) (total : I+J = s.card) :
    (∑ L ∈ s.powersetCard J, (I.factorial : ℚ≥0) * J.factorial * share R a I J u L) ≤
      (u.card.factorial : ℚ≥0) * (s.card-u.card).factorial * part R a u.card 0 I J := by
  have maps (L : Finset (Fin n)) (_ : L ∈ s.powersetCard J) :
      (u ∩ L).card ∈ range (u.card+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card inter_subset_left))
  rw [←sum_fiberwise_of_maps_to maps,part,←mul_assoc,mul_sum]
  apply sum_le_sum
  intro j _
  have eq (L : Finset (Fin n)) (m : L ∈ pool u s J j) :
      share R a I J u L = 2^(I*a + J*(a-4)) * factor R u.card (4-a) j 0 := by
    rw [share,(mem_filter.mp m).2]
  have count :
      ((pool u s J j).card : ℚ≥0) * I.factorial * J.factorial ≤
        (u.card.factorial : ℚ≥0) * (s.card-u.card).factorial *
          I.choose (u.card-j) * J.choose j := by
    exact_mod_cast poolCost sub total j
  change (∑ L ∈ pool u s J j, (I.factorial : ℚ≥0) * J.factorial * share R a I J u L) ≤ _
  rw [sum_congr rfl (fun L m => congrArg
      (fun x : ℚ≥0 => (I.factorial : ℚ≥0) * J.factorial * x) (eq L m)),
    sum_const,nsmul_eq_mul]
  change ((pool u s J j).card : ℚ≥0) * _ ≤ _
  refine le_trans (le_of_eq ?_) ((mul_le_mul' count
    (le_refl (2^(I*a + J*(a-4)) * factor R u.card (4-a) j 0))).trans_eq ?_) <;> ring

#print axioms poolPrice
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
