import Uniform2752QuietChoice
import Uniform2752QuietGroupPair

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the sum of a flat test function of the site vector over `witnessSupport` is at most the independent
fill-trial value `groupPhi` with every single slot and every active pair replaced.
Statement first. `support_group_le`: for a witness `w : WitnessV2 k q j` with `h1 m`, `h2 m` the first and second slot of each active
pair `m` (as in `choice_prod`), `Sg` the slots that are neither first nor second members, masses `M`, `Mb`, `MU` and rates with
`card ≤ M`, `Bounds` of the time-44 site distribution at the guard site `c = (fromRoute (coreWord k w.1)).site 44` for each single slot,
`PairOK` for each active pair with slices `A m = w.2.2.2.2.1 m` and `B m = w.2.2.2.2.2 m`, and `F` a `FlatFn c` test function:
`∑ x ∈ witnessSupport k w, F (sitesOf (routeOf k) x) ≤ groupPhi (routeOf k) c Sg (w.2.2.2.1) M a q (activePairSlots w) h1 h2 A B
  Mb MU aB qB aU qU F Sg (activePairSlots w)`.
Proof: `support_phi` over `support_cover`, then `choice_prod` identifies the count weight with `groupPhi` with nothing replaced, then
`quiet_group_le`.
The hypotheses are jointly satisfiable (for example `q = 0`, all pairs inactive). -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact PhysicalRanks
open scoped Classical BigOperators NNRat
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section

def singleSlots (k : Fin 3) {q j : ℕ} (w : WitnessV2 k q j) : Finset (Fin q) :=
  univ.filter fun h : Fin q => (∀ m, w.2.2.1 h ≠ SlotModeV2.pairFst m) ∧
    (∀ m, w.2.2.1 h ≠ SlotModeV2.pairSnd m)

theorem support_group_le (k : Fin 3) {q j : ℕ} (w : WitnessV2 k q j)
    (h1 h2 : Fin 4 → Fin q)
    (hm1 : ∀ m ∈ activePairSlots w, w.2.2.1 (h1 m) = SlotModeV2.pairFst m)
    (hm2 : ∀ m ∈ activePairSlots w, w.2.2.1 (h2 m) = SlotModeV2.pairSnd m)
    (hfa : ∀ h m, w.2.2.1 h = SlotModeV2.pairFst m → m ∈ activePairSlots w ∧ h = h1 m)
    (hsa : ∀ h m, w.2.2.1 h = SlotModeV2.pairSnd m → m ∈ activePairSlots w ∧ h = h2 m)
    (M a qq : Fin q → ℚ) (Mb MU aB qB aU qU : Fin 4 → ℚ)
    (F : (Fin q → Site) → ℚ)
    (hFl : FlatFn ((fromRoute (Reentry.coreWord k w.1)).site 44) F)
    (hM : ∀ h ∈ singleSlots k w, ((w.2.2.2.1 h).card : ℚ) ≤ M h)
    (hb : ∀ h ∈ singleSlots k w,
      Bounds ((fromRoute (Reentry.coreWord k w.1)).site 44)
        (distribution (Reentry.routeOf k) (w.2.2.2.1 h) (M h)
          ((fromRoute (Reentry.coreWord k w.1)).site 44)) (a h) (qq h))
    (hP : ∀ m ∈ activePairSlots w, PairOK (Reentry.routeOf k)
      ((fromRoute (Reentry.coreWord k w.1)).site 44) w.2.2.2.2.1 w.2.2.2.2.2 Mb MU aB qB aU qU m) :
    ∑ x ∈ witnessSupport k w, F (sitesOf (Reentry.routeOf k) x) ≤
      groupPhi (Reentry.routeOf k) ((fromRoute (Reentry.coreWord k w.1)).site 44)
        (singleSlots k w) w.2.2.2.1 M a qq (activePairSlots w) h1 h2 w.2.2.2.2.1 w.2.2.2.2.2
        Mb MU aB qB aU qU F (singleSlots k w) (activePairSlots w) := by
  have hsnd : ∀ (h : Fin q) (m : Fin 4), w.2.2.1 h = SlotModeV2.pairSnd m →
      m ∈ activePairSlots w := fun h m hm => (hsa h m hm).1
  have hcover := support_phi (Reentry.routeOf k) (witnessSupport k w) (choiceSet k w)
    (slotSet k w) F hFl.nn (support_cover k w hsnd)
  have hΦ : groupPhi (Reentry.routeOf k) ((fromRoute (Reentry.coreWord k w.1)).site 44)
        (singleSlots k w) w.2.2.2.1 M a qq (activePairSlots w) h1 h2 w.2.2.2.2.1 w.2.2.2.2.2
        Mb MU aB qB aU qU F ∅ ∅ =
      ∑ c ∈ choiceSet k w, ∑ e, (∏ h, (countSite (Reentry.routeOf k) (slotSet k w c h) (e h) : ℚ)) *
        F e := by
    unfold groupPhi
    calc _ = ∑ e : Fin q → Site, (∑ c ∈ choiceSet k w,
          ∏ h, (countSite (Reentry.routeOf k) (slotSet k w c h) (e h) : ℚ)) * F e := by
          refine sum_congr rfl fun e _ => ?_
          rw [choice_prod k w e h1 h2 hm1 hm2 hfa hsa]
          simp [hybW, pairW, singleSlots]
      _ = ∑ e : Fin q → Site, ∑ c ∈ choiceSet k w,
          (∏ h, (countSite (Reentry.routeOf k) (slotSet k w c h) (e h) : ℚ)) * F e :=
          sum_congr rfl fun e _ => sum_mul _ _ _
      _ = _ := sum_comm
  have hmode_fst : ∀ m m' : Fin 4, SlotModeV2.pairFst m = SlotModeV2.pairFst m' → m = m' := by
    intro m m' h
    simpa [SlotModeV2.pairFst] using h
  have hmode_snd : ∀ m m' : Fin 4, SlotModeV2.pairSnd m = SlotModeV2.pairSnd m' → m = m' := by
    intro m m' h
    simpa [SlotModeV2.pairSnd] using h
  have hmode_ne : ∀ m m' : Fin 4, SlotModeV2.pairFst m ≠ SlotModeV2.pairSnd m' := by
    intro m m' h
    simp [SlotModeV2.pairFst, SlotModeV2.pairSnd] at h
  have hd1 : ∀ m ∈ activePairSlots w, ∀ j ∈ singleSlots k w, h1 m ≠ j := by
    intro m hm j hj e
    exact (mem_filter.mp hj).2.1 m (e ▸ hm1 m hm)
  have hd2 : ∀ m ∈ activePairSlots w, ∀ j ∈ singleSlots k w, h2 m ≠ j := by
    intro m hm j hj e
    exact (mem_filter.mp hj).2.2 m (e ▸ hm2 m hm)
  have hdd : ∀ m ∈ activePairSlots w, h1 m ≠ h2 m := by
    intro m hm e
    have h := hm1 m hm
    rw [e, hm2 m hm] at h
    exact hmode_ne m m h.symm
  have hdp : ∀ m ∈ activePairSlots w, ∀ m' ∈ activePairSlots w, m ≠ m' →
      h1 m ≠ h1 m' ∧ h1 m ≠ h2 m' ∧ h2 m ≠ h1 m' ∧ h2 m ≠ h2 m' := by
    intro m hm m' hm' hne
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e
      have h := hm1 m hm
      rw [e, hm1 m' hm'] at h
      exact hne (hmode_fst _ _ h).symm
    · intro e
      have h := hm1 m hm
      rw [e, hm2 m' hm'] at h
      exact hmode_ne m m' h.symm
    · intro e
      have h := hm2 m hm
      rw [e, hm1 m' hm'] at h
      exact hmode_ne m' m h
    · intro e
      have h := hm2 m hm
      rw [e, hm2 m' hm'] at h
      exact hne (hmode_snd _ _ h).symm
  have hgl := quiet_group_le (Reentry.routeOf k)
    ((fromRoute (Reentry.coreWord k w.1)).site 44) (singleSlots k w) w.2.2.2.1 M a qq
    (activePairSlots w) h1 h2 w.2.2.2.2.1 w.2.2.2.2.2 Mb MU aB qB aU qU F hFl hM hb hP hd2 hd1 hdd hdp
  exact hcover.trans (hΦ.symm.le.trans hgl)

#print axioms support_group_le
end
end Uniform2754.ChainDetailed.Product
