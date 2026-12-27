import Uniform2752QuietSlots
import Uniform2752QuietSplit
import Uniform2752QuietFiber

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the sum over the prefix choices of the product of per-slot counts, in the shape of `groupPhi`.
Statement first. For a witness `w` and a site vector `e`, with `h1 m`, `h2 m` the first and second slot of pair `m` (slot modes
`pairFst m`, `pairSnd m`; every first and second slot belongs to an active pair and is the `h1`/`h2` of it), and `Sg` the slots whose
mode is neither `pairFst` nor `pairSnd`:
`∑ c ∈ choiceSet k w, ∏ h, countSite (routeOf k) (slotSet k w c h) (e h) =
  (∏ h ∈ Sg, countSite (routeOf k) (w.2.2.2.1 h) (e h)) *
   ∏ m ∈ activePairSlots w, ∑ p, countSite (routeOf k) (w.2.2.2.2.1 m p) (e (h1 m)) * countSite (routeOf k) (w.2.2.2.2.2 m p) (e (h2 m))`.
This is the weight of `groupPhi` with nothing replaced. Lemmas: `choiceSet_eq` (the choice set is a product set), `slotSet_single`,
`slotSet_fst`, `slotSet_snd`, `choice_prod`.
The hypotheses are jointly satisfiable (for example `q = 0`, all pairs inactive). -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact
open scoped Classical BigOperators NNRat
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
noncomputable section

theorem choiceSet_eq (k : Fin 3) {q j : ℕ} (w : WitnessV2 k q j) :
    choiceSet k w = Fintype.piFinset
      (fun m : Fin 4 => if m ∈ activePairSlots w then (univ : Finset (Reentry.Prefix4 k))
        else {defaultPrefix k w.1}) := by
  ext c
  simp only [choiceSet, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · intro hc m
    by_cases hm : m ∈ activePairSlots w
    · simp [hm]
    · simp [hm, hc m hm]
  · intro hc m hm
    have := hc m
    simpa [hm] using this

theorem slotSet_single (k : Fin 3) {q j : ℕ} (w : WitnessV2 k q j) (c : Fin 4 → Reentry.Prefix4 k)
    (h : Fin q) (hf : ∀ m, w.2.2.1 h ≠ SlotModeV2.pairFst m)
    (hs : ∀ m, w.2.2.1 h ≠ SlotModeV2.pairSnd m) : slotSet k w c h = w.2.2.2.1 h := by
  rcases hmode : w.2.2.1 h with _ | _ | _ | m | m
  · simp [slotSet, hmode]
  · simp [slotSet, hmode]
  · simp [slotSet, hmode]
  · exact absurd (by simpa [SlotModeV2.pairFst] using hmode) (hf m)
  · exact absurd (by simpa [SlotModeV2.pairSnd] using hmode) (hs m)

theorem slotSet_fst (k : Fin 3) {q j : ℕ} (w : WitnessV2 k q j) (c : Fin 4 → Reentry.Prefix4 k)
    (h : Fin q) (m : Fin 4) (hmode : w.2.2.1 h = SlotModeV2.pairFst m) :
    slotSet k w c h = w.2.2.2.2.1 m (c m) := by
  simp [slotSet, hmode, SlotModeV2.pairFst]

theorem slotSet_snd (k : Fin 3) {q j : ℕ} (w : WitnessV2 k q j) (c : Fin 4 → Reentry.Prefix4 k)
    (h : Fin q) (m : Fin 4) (hmode : w.2.2.1 h = SlotModeV2.pairSnd m) :
    slotSet k w c h = w.2.2.2.2.2 m (c m) := by
  simp [slotSet, hmode, SlotModeV2.pairSnd]

theorem choice_prod (k : Fin 3) {q j : ℕ} (w : WitnessV2 k q j) (e : Fin q → Site)
    (h1 h2 : Fin 4 → Fin q)
    (hm1 : ∀ m ∈ activePairSlots w, w.2.2.1 (h1 m) = SlotModeV2.pairFst m)
    (hm2 : ∀ m ∈ activePairSlots w, w.2.2.1 (h2 m) = SlotModeV2.pairSnd m)
    (hfa : ∀ h m, w.2.2.1 h = SlotModeV2.pairFst m → m ∈ activePairSlots w ∧ h = h1 m)
    (hsa : ∀ h m, w.2.2.1 h = SlotModeV2.pairSnd m → m ∈ activePairSlots w ∧ h = h2 m) :
    ∑ c ∈ choiceSet k w, ∏ h, (countSite (Reentry.routeOf k) (slotSet k w c h) (e h) : ℚ) =
      (∏ h ∈ (univ.filter fun h : Fin q => (∀ m, w.2.2.1 h ≠ SlotModeV2.pairFst m) ∧
          (∀ m, w.2.2.1 h ≠ SlotModeV2.pairSnd m)),
        (countSite (Reentry.routeOf k) (w.2.2.2.1 h) (e h) : ℚ)) *
      ∏ m ∈ activePairSlots w, ∑ p,
        (countSite (Reentry.routeOf k) (w.2.2.2.2.1 m p) (e (h1 m)) : ℚ) *
          (countSite (Reentry.routeOf k) (w.2.2.2.2.2 m p) (e (h2 m)) : ℚ) := by
  set Sg : Finset (Fin q) := univ.filter fun h : Fin q => (∀ m, w.2.2.1 h ≠ SlotModeV2.pairFst m) ∧
    (∀ m, w.2.2.1 h ≠ SlotModeV2.pairSnd m) with hSg
  have hprod : ∀ c : Fin 4 → Reentry.Prefix4 k,
      ∏ h, (countSite (Reentry.routeOf k) (slotSet k w c h) (e h) : ℚ) =
        (∏ h ∈ Sg, (countSite (Reentry.routeOf k) (w.2.2.2.1 h) (e h) : ℚ)) *
          ∏ m ∈ activePairSlots w,
            ((countSite (Reentry.routeOf k) (w.2.2.2.2.1 m (c m)) (e (h1 m)) : ℚ) *
              (countSite (Reentry.routeOf k) (w.2.2.2.2.2 m (c m)) (e (h2 m)) : ℚ)) := by
    intro c
    rw [prod_split Sg (activePairSlots w) h1 h2
      (fun h => (countSite (Reentry.routeOf k) (slotSet k w c h) (e h) : ℚ))]
    · congr 1
      · refine prod_congr rfl fun h hh => ?_
        have hh' := (mem_filter.mp hh).2
        rw [slotSet_single k w c h hh'.1 hh'.2]
      · refine prod_congr rfl fun m hm => ?_
        rw [slotSet_fst k w c (h1 m) m (hm1 m hm), slotSet_snd k w c (h2 m) m (hm2 m hm)]
    · intro h
      rcases hmode : w.2.2.1 h with _ | _ | _ | m | m
      · left
        refine mem_filter.mpr ⟨mem_univ _, fun m => ?_, fun m => ?_⟩ <;>
          simp [hmode, SlotModeV2.pairFst, SlotModeV2.pairSnd]
      · left
        refine mem_filter.mpr ⟨mem_univ _, fun m => ?_, fun m => ?_⟩ <;>
          simp [hmode, SlotModeV2.pairFst, SlotModeV2.pairSnd]
      · left
        refine mem_filter.mpr ⟨mem_univ _, fun m => ?_, fun m => ?_⟩ <;>
          simp [hmode, SlotModeV2.pairFst, SlotModeV2.pairSnd]
      · right; left
        obtain ⟨ha, hh⟩ := hfa h m (by simpa [SlotModeV2.pairFst] using hmode)
        exact ⟨m, ha, hh⟩
      · right; right
        obtain ⟨ha, hh⟩ := hsa h m (by simpa [SlotModeV2.pairSnd] using hmode)
        exact ⟨m, ha, hh⟩
    · intro m hm m' hm' e'
      have h1 := hm1 m hm
      have h2 := hm1 m' hm'
      rw [e'] at h1
      rw [h1] at h2
      simpa [SlotModeV2.pairFst] using h2
    · intro m hm m' hm' e'
      have h1 := hm2 m hm
      have h2 := hm2 m' hm'
      rw [e'] at h1
      rw [h1] at h2
      simpa [SlotModeV2.pairSnd] using h2
    · intro m hm j hj e'
      have hj' := (mem_filter.mp hj).2.1 m
      have h1 := hm1 m hm
      rw [e'] at h1
      exact hj' h1
    · intro m hm j hj e'
      have hj' := (mem_filter.mp hj).2.2 m
      have h1 := hm2 m hm
      rw [e'] at h1
      exact hj' h1
    · intro m hm m' hm' e'
      have h1 := hm1 m hm
      have h2 := hm2 m' hm'
      rw [e', h2] at h1
      simp [SlotModeV2.pairFst, SlotModeV2.pairSnd] at h1
  calc ∑ c ∈ choiceSet k w, ∏ h, (countSite (Reentry.routeOf k) (slotSet k w c h) (e h) : ℚ)
      = ∑ c ∈ choiceSet k w,
        (∏ h ∈ Sg, (countSite (Reentry.routeOf k) (w.2.2.2.1 h) (e h) : ℚ)) *
          ∏ m ∈ activePairSlots w,
            ((countSite (Reentry.routeOf k) (w.2.2.2.2.1 m (c m)) (e (h1 m)) : ℚ) *
              (countSite (Reentry.routeOf k) (w.2.2.2.2.2 m (c m)) (e (h2 m)) : ℚ)) :=
        sum_congr rfl fun c _ => hprod c
    _ = (∏ h ∈ Sg, (countSite (Reentry.routeOf k) (w.2.2.2.1 h) (e h) : ℚ)) *
        ∑ c ∈ choiceSet k w, ∏ m ∈ activePairSlots w,
            ((countSite (Reentry.routeOf k) (w.2.2.2.2.1 m (c m)) (e (h1 m)) : ℚ) *
              (countSite (Reentry.routeOf k) (w.2.2.2.2.2 m (c m)) (e (h2 m)) : ℚ)) := by
        rw [mul_sum]
    _ = _ := by
        rw [choiceSet_eq, choice_sum (activePairSlots w) (defaultPrefix k w.1)
          (fun m p => (countSite (Reentry.routeOf k) (w.2.2.2.2.1 m p) (e (h1 m)) : ℚ) *
            (countSite (Reentry.routeOf k) (w.2.2.2.2.2 m p) (e (h2 m)) : ℚ))]

#print axioms choiceSet_eq
#print axioms choice_prod
end
end Uniform2754.ChainDetailed.Product
