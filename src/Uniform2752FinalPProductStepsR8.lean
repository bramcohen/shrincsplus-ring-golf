import Uniform2752FinalPProductStepsR5
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
namespace Uniform2754.ChainDetailed.Product
open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.RankStep
open scoped Classical BigOperators NNRat
noncomputable section
namespace StepsR
variable [Fact (RankStepHolds sharedEBank)]
omit [Fact (RankStepHolds sharedEBank)] in
theorem rootSet_piFinset_eq_coreSetFiber (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
  (K : Finset (Fin q)) :
  Fintype.piFinset
   (Reentry.rootSet (Reentry.routeOf k)
     (Contacts.fromRoute (Reentry.coreWord k z)) K) =
   coreSetFiber k q z.1 K := by
 have hA := Reentry.canonical k
 have hz0 : ((Contacts.fromRoute (Reentry.coreWord k z)).site 0).val = z.1.val := hA.1 z
 ext a
 simp only [Fintype.mem_piFinset, Reentry.rootSet, coreSetFiber, mem_filter_iff,
  Finset.mem_univ, true_and]
 constructor
 · intro hall
   ext h
   simp only [mem_filter_iff, Finset.mem_univ, true_and]
   rw [← hall h, Fin.ext_iff (a := (Reentry.routeOf k (a h)).site 0), hA.1 (a h), hz0,
    Fin.ext_iff]
 · intro hK h
   rw [← hK]
   simp only [mem_filter_iff, Finset.mem_univ, true_and]
   rw [Fin.ext_iff, hA.1 (a h), hz0, Fin.ext_iff]
omit [Fact (RankStepHolds sharedEBank)] in
theorem statusToMix_zero_eq_rsRoot {q : ℕ} (K : Finset (Fin q))
  (R : Fin 11 → Fin q → Reentry.Run) (j₀ : Fin q) (hK : K.card = j₀.val + 1) :
  statusToMix 0 (recStatus K R 0) = CellCommon.rsRoot j₀ := by
 let s_kind (h : Fin q) := Reentry.Paired.ChainHistory.kind 0 (recStatus K R 0 h)
 have hkind : ∀ h : Fin q, s_kind h = if h ∈ K then .center else .free := by
  intro h
  dsimp only [s_kind]
  rw [recStatus_zero]
  unfold Reentry.Paired.rootGroup
  by_cases hh : h ∈ K
  · rw [if_pos hh, if_pos hh]; rfl
  · rw [if_neg hh, if_neg hh]; rfl
 have hcen : Reentry.Paired.ChainHistory.population s_kind .center = j₀.val + 1 := by
  unfold Reentry.Paired.ChainHistory.population
  have heq : (Finset.univ.filter fun h : Fin q => s_kind h = .center) = K := by
   ext h
   simp only [mem_filter_iff, Finset.mem_univ, true_and, hkind h]
   by_cases hh : h ∈ K <;> simp [hh]
  rw [heq, hK]
 have hzero : ∀ c : Reentry.Paired.ChainHistory.Kind,
   c ≠ .center → c ≠ .free → Reentry.Paired.ChainHistory.population s_kind c = 0 := by
  intro c hnc hnf
  unfold Reentry.Paired.ChainHistory.population
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro h hh
  have heq := (mem_filter_iff.mp hh).2
  rw [hkind h] at heq
  by_cases hk : h ∈ K
  · rw [if_pos hk] at heq; exact hnc heq.symm
  · rw [if_neg hk] at heq; exact hnf heq.symm
 unfold statusToMix ChainDetailed.state ChainCompact.End.asState CellCommon.rsRoot
 change Mix.State.mk (Reentry.Paired.ChainHistory.population s_kind .center)
  (Reentry.Paired.ChainHistory.population s_kind .one)
  (Reentry.Paired.ChainHistory.population s_kind .two)
  (Reentry.Paired.ChainHistory.population s_kind .fresh)
  (Reentry.Paired.ChainHistory.population s_kind .older) = _
 rw [hcen,
  hzero .one (by decide) (by decide),
  hzero .two (by decide) (by decide),
  hzero .fresh (by decide) (by decide),
  hzero .older (by decide) (by decide)]
#print axioms StepsR.blockEntries_eq_arrivals_sub_wide
#print axioms StepsR.fullFrom_iff_all_retained
#print axioms StepsR.complete_record_leaf_le
#print axioms StepsR.drop_sector_leaf_le
end StepsR
end
end Uniform2754.ChainDetailed.Product
