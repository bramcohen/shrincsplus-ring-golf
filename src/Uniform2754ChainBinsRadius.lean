import Uniform2754ChainBinsScalar
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory ChainBins.Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {s : H → Kind} {d : ℚ} {T : ℕ → ℚ} {G : Table H}

def Radius (u b : ℕ) (s : H → Kind) (d : ℚ) (T z : ℕ → ℚ) (cut : ℕ) :=
  ∀ (A W L : Finset H), A ⊆ Group.pool s .free → W ⊆ Group.pool s .older → L ⊆ Group.pool s .fresh →
    scalarBill u b s A W L d T (decide (population s .center + (A.card+W.card+L.card) ≤ cut)) ≤
      z (A.card+W.card+L.card)

theorem cover (hd : 1 ≤ d) (nt : ∀ j ≤ Fintype.card H, 0 ≤ T j)
    (cap : ∀ s i, G s i ≤ Uniform2754.Small.scalarTable d T s i)
    {z : ℕ → ℚ} {cut : ℕ} (hr : Radius u b s d T z cut) (i : ℕ) :
    Cover u b s G i (Uniform2754.Small.waived z (Uniform2754.Small.fee d s)) := by
  intro a ha q hq l hl
  obtain ⟨A,sa,ca⟩ := exists_subset_card_eq ha
  obtain ⟨W,sw,cw⟩ := exists_subset_card_eq hq
  obtain ⟨L,sl,cl⟩ := exists_subset_card_eq hl
  refine ⟨s,A,W,L,fun _ => rfl,sa,sw,sl,ca,cw,cl,?_⟩
  intro peak
  subst a q l
  have h := hr A W L sa sw sl
  refine (priceBound hd nt cap u b s i (fun _ => peak) A W L (decide (population s .center + (A.card+W.card+L.card) ≤ cut))).trans ?_
  have nd : 0 ≤ d := le_trans zero_le_one hd
  have pf : 0 ≤ fee d s := by unfold fee;positivity
  have pu : 0 ≤ uplift A.card W.card L.card := by unfold uplift;split_ifs <;> norm_num
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h pu) pf

theorem scalarCheck (u b cut : ℕ) (z : ℕ → ℕ → ℚ) (hd : 1 ≤ d)
    {prev : ℕ → ℚ} (hr : 0 ≤ rFee u b)
    (symm : Symm G) (ng : ∀ s i, 0 ≤ G s i)
    (nt : ∀ j ≤ Fintype.card H, 0 ≤ T j)
    (cap : ∀ s i, G s i ≤ Uniform2754.Small.scalarTable d T s i)
    (nz : ∀ k ≤ Fintype.card H, ∀ j, 0 ≤ z k j)
    (price : ∀ k ≤ Fintype.card H, ∀ j ≤ Fintype.card H-k,
      Uniform2754.Small.selected (rFee u b) 4 (Fintype.card H-k) j (z k) ≤ prev k*d^j)
    (radius : ∀ s : H → Kind, valid b s → Radius u b s d T (z (population s .center)) cut) :
    Check u b (Uniform2754.Small.scalarTable d prev) G := by
  apply Uniform2754.Small.scalar_step u b z hd hr symm ng nz price
  intro s hs i _
  exact cover hd nt cap (radius s hs) i

#print axioms scalarCheck
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
