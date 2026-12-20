import Uniform2754HighEndpointReturnEach

/-! A restriction of the history event may be discarded before charging return tiles.
The history probability in the price is unchanged. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000

variable {n j : ℕ} {k : Fin 3} {x : Ticket} (v : Population k n j x)
  {A : Bucket n → Prop}

/-- At level ten, express the alias factor directly as a product of arc prices. -/
theorem aliasArcs (S : Finset Cover.Tile) (hS : retPred S) :
    (∏ τ ∈ S, aliasWeight τ.2) =
      ∏ τ ∈ S, ((_root_.Uniform2754.EndCovers.arcWeight τ.1 τ.2.toNat : ℚ) / 1024) := by
  rw [prodAlias S hS]
  unfold _root_.Uniform2754.EndCoverDP.Pack.tileWeight
  rw [prod_div_distrib, prod_const]

/-- P3 for fixed owners. Each distinct owner pays once and each return pays its arc price. -/
theorem Population.perMarker {b : Bucket n} {xs : List (Cover.Mark (Fin n))}
    {g : List Cover.Tile} {S : Finset Cover.Tile}
    (last : j+11 ≤ 46) (sub : ∀ a, A a → history v.H a) (hb : A b)
    (e : realization k x j 11 b xs) (hg : xs.map Cover.forget = g) (hs : retTiles xs = S) :
    probability (fun a => A a ∧ shape k (Event.path k x) j xs a) ≤
      (probability (history v.H) * sizeFactor g.length *
        ∏ τ ∈ S, ((_root_.Uniform2754.EndCovers.arcWeight τ.1 τ.2.toNat : ℚ) / 1024)) *
          ∏ a ∈ owners xs, v.unit a := by
  have len : xs.length = g.length := by rw [← hg, List.length_map]
  have up := v.eachR last (sub b hb) e
  rw [len, aliasArcs _ (retPredOf e), hs, mul_right_comm] at up
  refine le_trans (probMono ?_) up
  exact fun a h => ⟨sub a h.1,h.2⟩

/-- P3 summed over owner assignments to a fixed template and return set. -/
theorem Population.perTemplate (last : j+11 ≤ 46) (sub : ∀ a, A a → history v.H a)
    (g : List Cover.Tile) (S : Finset Cover.Tile) (hS : retPred S) :
    probability (fun b => A b ∧ ∃ xs, realization k x j 11 b xs ∧ xs.map Cover.forget = g ∧
        retTiles xs = S) ≤
      (probability (history v.H) * sizeFactor g.length *
        ∏ τ ∈ S, ((_root_.Uniform2754.EndCovers.arcWeight τ.1 τ.2.toNat : ℚ) / 1024)) *
          orderedCost univ v.unit (g.length - S.card) := by
  rw [← aliasArcs S hS]
  have nn : 0 ≤ probability (history v.H) * sizeFactor g.length :=
    mul_nonneg (probNN _) (by unfold sizeFactor; split <;> norm_num)
  apply fixedReturn k x _ nn A g S v.unit v.unitNN
  intro b xs hb e hg
  have up := v.perMarker last sub hb e hg rfl
  rw [← aliasArcs _ (retPredOf e), mul_right_comm] at up
  exact up

#print axioms aliasArcs
#print axioms Population.perMarker
#print axioms Population.perTemplate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
