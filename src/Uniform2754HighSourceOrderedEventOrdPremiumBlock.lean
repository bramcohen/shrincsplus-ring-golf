import Uniform2754HighSourceOrderedEventOrdPremiumPrice
import Uniform2754HighSourceOrderedEventOrdPremiumRoots

/-! A sufficient price test for the conditional expectation of a block
continuation. The cut test charges joint visits, including shared ones.
Only the two-cell Catalan term is needed in the comparison. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {D : Type} [Fintype D] [DecidableEq D] {q : ℕ}
    (k : Fin 3) (p : Contacts.Path) (day : D → ℕ)

theorem premium_block (a T : ℕ) (ha : ∀ d, a ≤ day d)
    (hat : a ≤ T) (ht : T ≤ 46) (hcut : T ≤ a + 10)
    (H : Fin q → Ticket → Prop) (r : ℕ → ℚ) (hr : ∀ t, 0 ≤ r t)
    (hin : ∀ t (i : Fin q) (v : Site), a ≤ t → t ≤ a + 9 →
      (∃ x, DescZ (p.site a) (t - a) x ∧ ∃ b b' : Bool, step v b = step x b') →
      probability (fun y => H i y ∧ heldBy k y (Contacts.Cell.vis t v)) ≤ probability (H i) * r t)
    (W : Finset Site → ℚ) (hW : ∀ Y, 0 ≤ W Y)
    (hbase : ∀ S : Finset D, S.Nonempty → ∀ Y,
      BoxIH (BlockCls k (p.site a) a H T Y) (fun b : Bucket q =>
        (∀ x ∈ Y ∪ maskRoots p day S T, OpenJ k b (46 - T) T x) ∧
        FutV k (maskRoots p day S) b (T + 1)) (fun _ => W Y))
    (hD : Fintype.card D ≤ 4) (premium : D → ℚ)
    (hp : ∀ d, (4 * (q * r (day d + 1)))^2 ≤ premium d)
    (hu : ∀ d, premium d ≤ 1/8)
    (hprice : ∀ S : Finset D, S.Nonempty →
      VrecVT q r (maskRoots p day S) W (T-a) a ∅ ≤
        twoCell (fun d => q * r (day d + 1)) S)
    (V : Finset D → ℚ) (hv : ∀ S, V ∅ ≤ V S) :
    ∑ S, jointMass (history H) (openMask k p day) S * V S ≤
      probability (history H) * ∑ S, maskMass premium S * V S := by
  apply mask_compare _ _ _ V hv
  intro S hs
  refine (mask_cut k p day a T ha hat ht hcut H r hr hin S W hW (hbase S hs)).trans ?_
  exact mul_le_mul_of_nonneg_left ((hprice S hs).trans
    (premium_floor hD _ premium hp hu S)) (probNN _)

#print axioms premium_block
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
