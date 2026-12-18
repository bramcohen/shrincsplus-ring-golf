import Uniform2754ChainDetailedSpill
namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]

open ChainBins.Group
theorem fallbackPrice {q u b : ℕ} (blob : Full.Blob) (p : S) (s : H → Kind)
    (i : ℕ) (peak : Fin 4) (A W L : Finset H) (sa : A ⊆ pool s .free) (sw : W ⊆ pool s .older)
    (sl : L ⊆ pool s .fresh) (eq : Fintype.card H=q) (hu : Width u) (hb : b < 11)
    (hq : 1 ≤ q) (cap : q ≤ 28) (hs : valid b s)
    (hc : Mix.count (state s) ≤ ChainCompact.Page.cap q)
    (ne : ¬Full.detailed q b (state s) (A.card+W.card) L.card) :
    Group.subtotal u b s (fun _ => peak) (counted (nextTable p q u (b+1))) i A W L ≤
      ChainDetailed.route blob p q u b (state s) i (A.card+W.card) L.card (spikeW A.card W.card L.card) := by
  subst q
  let m := A.card+W.card+L.card
  have size : (state s).k+m ≤ Fintype.card H := by
    have e := rosterCard sa sw sl
    have h := card_le_univ (roster s A W L)
    change population s .center+(A.card+W.card+L.card) ≤ _
    omega
  apply le_trans _ (waivedPrice blob p _ i _ _ _ hu hb hq cap hc size ne)
  rw [←bookEq _ _ _ _ rfl]
  have r := Small.Packed.Series.fallbackRadius hu hq cap hb s hs A W L sa sw sl
  have hd : 1 ≤ (111/100:ℚ) := by norm_num
  let T := Small.Packed.bound (Small.Packed.Series.bank (Fintype.card H)) u (b+1)
  have nt : ∀ j ≤ Fintype.card H, 0 ≤ T j := by intro j _;unfold T Small.Packed.bound;positivity
  refine (Spill.dropPrice hd nt (fun v j => blendLe _ _ (fallback u) _ v j) u b s i
    (fun _ => peak) A W L (decide (population s .center + m ≤ 8))).trans ?_
  have eq : Spill.afterFee (111/100) s L.card = (111/100)^spent (state s) L.card := by
    have e : L.card ≤ population s .fresh := card_le_card sl
    simp only [Spill.afterFee,spent,state,End.asState,←pow_mul,←pow_add]
    rw [Nat.add_sub_assoc e]
  rw [eq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r
    (by unfold Spill.uplift;split_ifs <;> norm_num)) (by positivity)
#print axioms fallbackPrice
end
end Uniform2754.ChainDetailed
