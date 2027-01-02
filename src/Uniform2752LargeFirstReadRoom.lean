import Uniform2752LargeFirstReadRejected
import Uniform2752LargeFirstForcedTurn

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix UnionLaw BoundaryFrame Contacts.Sieve.Large
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

def room (q : ℕ) (t : Timeline) :=
  ∀ z : Fin 11, (t.state z.castSucc).1.val + (t.arrivals z).val ≤ q

theorem room_of_counts {q : ℕ} {k : Fin 3} {v : Draws k q} {r : Ticket} {t : Timeline}
    (h : tapeCounts (bundle45 k v) (Event.path k r) t) : room q t := by
  intro z
  obtain ⟨enter,_,add⟩ := h z
  have dis := Ordering.separate _ (BoundaryFrame.same_run (bundle45 k v) (Event.path k r) z)
  rw [enter,add,← card_union_of_disjoint dis]
  exact (card_le_univ _).trans (Fintype.card_fin q).le

theorem net_nonneg (p : Tariff) (k : Fin 3) (t : Timeline) (c : Change) (j : ℕ)
    (z : Fin 11) (m : Miss) : 0 ≤ p.netPrice k t c j z m := by
  unfold netPrice
  dsimp only
  refine mul_nonneg (mul_nonneg ?_ ?_) (Slots.toll0 ..)
  · split <;> positivity
  · unfold Rank.orderedPrice
    dsimp only
    positivity

variable {q h : ℕ} {L Y : Type} [Fintype L] [Fintype Y]
    (P : Plan q) (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (δ : Fin h → Shift)
    (D : Finset (List Arc)) (r : Ticket) (M : Fin 11 → Miss)
    (names : Draws k q → L → Finset Y) (live : Draws k q → L → Prop)
    (keep : L → (xs : List Arc) → Fin xs.length → Fin q → Prop)

theorem crowded (d : ℕ) (β share front : ℚ) (c : Change) (x : p.History k t c)
    (nn : 0 ≤ front) (bad : ¬ room q t) :
    priced P k j t S K T δ D r M names live keep d β share
      (front * ((p.terminalRate t : ℚ) / 2048)^h * (∏ z, p.netPrice k t c j z (M z)) *
        ∏ a, (1 / (p.volume k t r c x a : ℚ))) := by
  refine ⟨fun _ _ _ => 0,?_,?_⟩
  · intro xs _ _ m _ a _
    have empty : jointRecords P k j t S δ r M names live keep xs m a = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨row,f,e⟩ hr
      exact bad (room_of_counts (sites_of_record P k j t S δ r M names live keep xs m a row f e hr).2.2.2.1)
    simp [empty]
  · simp only [taggedPrice,mul_zero,sum_const_zero]
    refine mul_nonneg (mul_nonneg (mul_nonneg nn (by positivity))
      (prod_nonneg fun _ _ => net_nonneg ..)) (prod_nonneg fun _ _ => by positivity)

#print axioms crowded
#print axioms room_of_counts
#print axioms net_nonneg
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
