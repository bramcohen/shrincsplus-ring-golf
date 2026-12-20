import Uniform2754IncompleteWaveCharge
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
variable {u s L : Finset (Fin n)} {I J r j : ℕ}

def pool (u s : Finset (Fin n)) (J j : ℕ) :=
  (s.powersetCard J).filter fun L => (u ∩ L).card = j

theorem poolBound (sub : u ⊆ s) (J j : ℕ) :
    (pool u s J j).card ≤ u.card.choose j * (s.card-u.card).choose (J-j) := by
  rw [←card_sdiff_of_subset sub,←card_powersetCard,←card_powersetCard,←card_product]
  apply card_le_card_of_injOn (fun L => (u ∩ L,L \ u))
  · intro L h
    obtain ⟨m,eq⟩ := mem_filter.mp h
    obtain ⟨a,b⟩ := mem_powersetCard.mp m
    have c := card_sdiff_add_card_inter L u
    rw [inter_comm L u] at c
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,eq⟩,
      mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr
        ⟨a (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩,by change (L \ u).card = J-j; omega⟩⟩
  intro L _ K _ e
  change (u ∩ L,L \ u) = (u ∩ K,K \ u) at e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  ext x
  by_cases m : x ∈ u
  · simpa [m] using (show x ∈ u ∩ L ↔ x ∈ u ∩ K by rw [a])
  simpa [m] using (show x ∈ L \ u ↔ x ∈ K \ u by rw [b])

theorem switchCounts (a : j ≤ r) (b : j ≤ J) (c : r-j ≤ I) :
    r.choose j * (I+J-r).choose (J-j) * I.factorial * J.factorial =
      r.factorial * (I+J-r).factorial * I.choose (r-j) * J.choose j := by
  have d : J-j ≤ I+J-r := by omega
  conv_lhs =>
    rw [←Nat.choose_mul_factorial_mul_factorial c,←Nat.choose_mul_factorial_mul_factorial b]
  conv_rhs =>
    rw [←Nat.choose_mul_factorial_mul_factorial a,←Nat.choose_mul_factorial_mul_factorial d]
  rw [show I+J-r-(J-j) = I-(r-j) by omega]
  ring

theorem poolCost (sub : u ⊆ s) (total : I+J = s.card) (j : ℕ) :
    (pool u s J j).card * I.factorial * J.factorial ≤
      u.card.factorial * (s.card-u.card).factorial * I.choose (u.card-j) * J.choose j := by
  by_cases h : (pool u s J j).Nonempty
  · obtain ⟨L,m⟩ := h
    obtain ⟨a,b⟩ := mem_filter.mp m
    obtain ⟨c,d⟩ := mem_powersetCard.mp a
    have x := card_le_card (show u ∩ L ⊆ u from inter_subset_left)
    have y := card_le_card (show u ∩ L ⊆ L from inter_subset_right)
    have z := card_le_card (union_subset sub c)
    have w := card_union_add_card_inter u L
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (poolBound sub J j))).trans_eq ?_
    rw [←total]
    exact switchCounts (by omega) (by omega) (by omega)
  simp [not_nonempty_iff_eq_empty.mp h]

#print axioms poolCost
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
