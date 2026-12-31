import Uniform2752FinalPProductRankBridge6
import Uniform2752FinalPProductRankStep
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product
open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open scoped Classical BigOperators
def RankCert.fullSlices : List (ℕ × ℕ × ℕ × ℕ) :=
 [(0, 0, 0, 8), (1, 0, 0, 8), (1, 1, 0, 7), (1, 2, 0, 6), (1, 3, 0, 5),
   (1, 4, 0, 4), (2, 0, 0, 8), (2, 1, 0, 7), (2, 2, 0, 6), (2, 3, 0, 5),
   (2, 4, 0, 4), (4, 0, 0, 8), (4, 1, 0, 7), (4, 2, 0, 6), (4, 3, 0, 5),
   (4, 4, 0, 4), (5, 0, 0, 8), (5, 1, 0, 7), (5, 2, 0, 6), (5, 3, 0, 5),
   (5, 4, 0, 4)]
def RankCert.FullSlicesHold : Prop :=
 ∀ q ∈ RankCert.fullSlices, RankCert.checkShapeSlice q.1 q.2.1 q.2.2.1 q.2.2.2 = true
open RankStep (rowV2) in
def RankStepHoldsNarrow (eBank : CellCommon.EdgeBank) : Prop :=
 ∀ {H : Type} [Fintype H] [DecidableEq H]
   {u b : ℕ} (_hu : u = 16 ∨ u = 32) (_hb : b < 11)
   (s : H → Reentry.Paired.ChainHistory.Kind)
   {A W L : Finset H}
   (_hA : A ⊆ Reentry.ChainBins.Group.pool s .free)
   (_hW : W ⊆ Reentry.ChainBins.Group.pool s .older)
   (_hL : L ⊆ Reentry.ChainBins.Group.pool s .fresh)
   {outR : ℕ} {sw sh_bool : Bool}
   (_hmode : RankCert.RoleModeMatch A W L outR sw sh_bool)
   (_hkm : Reentry.Paired.ChainHistory.population s .center + (A.card + W.card + L.card) ≤ 8)
   (_hm4 : A.card + W.card + L.card ≤ 4)
   {vShift : ℕ} (_hb0 : b = 0 → A.card + W.card + L.card = 0 ∧ vShift = 0)
   (_hrole : if shapeOf u b < 4 ∨ A.card + W.card + L.card = 0 then outR = 0 else outR < 3)
   (d : Fin 4) {r : ℕ} (_hr : r ≤ 48)
   (V_exit : ℕ → ℕ → ℕ → ℚ)
   (_hV_nn : ∀ ea eb r', r' ≤ 48 → 0 ≤ V_exit ea eb r')
   (_hV_anti : ∀ ea eb r', r' < 48 → V_exit ea eb (r' + 1) ≤ V_exit ea eb r'),
   let P := Reentry.ChainBins.Group.roster s A W L
   let k' := Reentry.Paired.ChainHistory.population s .center
   let m := A.card + W.card + L.card
   (∑ p : Reentry.ChainBins.Group.Pick u b s P,
     (∏ j : ↥P, Reentry.ChainBins.Group.localCost sw sh_bool d (s j.val)
       (Reentry.ChainBins.Group.emit p j)) *
     ((∑ z : ↥P → Fin (Paths.radix b),
       rowV2 b m r vShift (Uniform2754.ChainActive.runs p) z
        (V_exit (Uniform2754.ChainActive.counts p .two)
          (Uniform2754.ChainActive.counts p .one))) /
       (Paths.radix b : ℚ) ^ P.card)) ≤
   (((eBank.get (groupIdx (shapeOf u b) outR k' m)).map fun e =>
     laneMix (fun _ _ r' => V_exit e.a e.b r') 0 ⟨0, 0, 0, 0, 0⟩ r vShift
      (edgeVec e)).sum) / (2 : ℚ) ^ 60
end Uniform2754.ChainDetailed.Product
