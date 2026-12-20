import Uniform2754HighSourceOrderedEventOrdChainCoord
/-!
A cut site far from a small heavy set (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names, imports OrdChainCoord.

The numerics show that the exact-line cut of the one-date step loses nothing (loss 1.000) when the cut site `c - 1` is an orphan-only site
away from every heavy site (the kids of `S` and the root kids).  This is the existence statement for such a cut: a pigeonhole count.

* `exists_far_site` : if the heavy set `H` of the 2049-cycle has `7 * |H| < 2049`, there is a site `c` with the 7 sites `c - 3, ..., c + 3`
  all outside `H`.
* `exists_far_site_of_card` : the same with an explicit bound `|H| <= 292`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem exists_far_site (H : Finset (ZMod 2049)) (hH : 7 * H.card < 2049) :
    ∃ c : ZMod 2049, ∀ j : ℕ, j < 7 → c + (j : ZMod 2049) - 3 ∉ H := by
  have hN : (H.biUnion fun h => (Finset.range 7).image (fun j : ℕ => h + 3 - (j : ZMod 2049))).card <
      (Finset.univ : Finset (ZMod 2049)).card := by
    calc (H.biUnion fun h => (Finset.range 7).image (fun j : ℕ => h + 3 - (j : ZMod 2049))).card
        ≤ ∑ h ∈ H, ((Finset.range 7).image (fun j : ℕ => h + 3 - (j : ZMod 2049))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ h ∈ H, 7 := by
          refine Finset.sum_le_sum fun h _ => ?_
          have := Finset.card_image_le (s := Finset.range 7) (f := fun j : ℕ => h + 3 - (j : ZMod 2049))
          simpa using this
      _ = 7 * H.card := by simp [mul_comm]
      _ < 2049 := hH
      _ = (Finset.univ : Finset (ZMod 2049)).card := by rw [Finset.card_univ, ZMod.card]
  obtain ⟨c, _, hc⟩ : ∃ e ∈ (Finset.univ : Finset (ZMod 2049)),
      e ∉ (H.biUnion fun h => (Finset.range 7).image (fun j : ℕ => h + 3 - (j : ZMod 2049))) := by
    first
    | exact Finset.exists_mem_notMem_of_card_lt_card hN
    | exact Finset.exists_mem_not_mem_of_card_lt_card hN
  refine ⟨c, fun j hj hmem => hc ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨c + (j : ZMod 2049) - 3, hmem, ?_⟩
  rw [Finset.mem_image]
  exact ⟨j, Finset.mem_range.2 hj, by ring⟩

theorem exists_far_site_of_card (H : Finset (ZMod 2049)) (hH : H.card ≤ 292) :
    ∃ c : ZMod 2049, ∀ j : ℕ, j < 7 → c + (j : ZMod 2049) - 3 ∉ H :=
  exists_far_site H (by omega)

#print axioms exists_far_site
#print axioms exists_far_site_of_card
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
