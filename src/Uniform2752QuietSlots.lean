import Uniform2752FinalPCstDefsV2

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the product cover of `witnessSupport`.
Statement first. For a witness `w : WitnessV2 k q j` and a choice `c : Fin 4 → Prefix4 k` of one depth-4 prefix per coupled pair,
`slotSet k w c h` is the set for slot `h`: `A m (c m)` for a first member of pair `m`, `B m (c m)` for a second member, and
the slot's own set `S h` otherwise. `choiceSet k w` is the finite set of choices that are the default prefix
(`(w.1.1, read (routeOf k w.1) 0 4)`) at every inactive pair, so it has one free prefix per active pair.
`support_cover` (given that a second member's pair is active): every `a ∈ witnessSupport k w` lies in `Fintype.piFinset (slotSet k w c)` for some `c ∈ choiceSet k w`.
`snd_active`: for a valid witness (`validWitnessV2`) a second member's pair is active.
With `cover_sum_le` (Uniform2752QuietCover) this reduces the sum over `witnessSupport` to a sum of product sums.
The hypotheses are jointly satisfiable (for example `q = 0`). -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact
open scoped Classical BigOperators NNRat
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
noncomputable section

def slotSet (k : Fin 3) {q j : ℕ} (w : WitnessV2 k q j) (c : Fin 4 → Reentry.Prefix4 k) (h : Fin q) :
    Finset (Reentry.Core k) :=
  match w.2.2.1 h with
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl m))) => w.2.2.2.2.1 m (c m)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr m))) => w.2.2.2.2.2 m (c m)
  | _ => w.2.2.2.1 h

def defaultPrefix (k : Fin 3) (z : Reentry.Core k) : Reentry.Prefix4 k :=
  (z.1, Reentry.read (Reentry.routeOf k z) 0 4)

def choiceSet (k : Fin 3) {q j : ℕ} (w : WitnessV2 k q j) : Finset (Fin 4 → Reentry.Prefix4 k) :=
  univ.filter fun c => ∀ m, m ∉ activePairSlots w → c m = defaultPrefix k w.1

theorem support_cover (k : Fin 3) {q j : ℕ} (w : WitnessV2 k q j)
    (hsnd : ∀ (h : Fin q) (m : Fin 4), w.2.2.1 h = SlotModeV2.pairSnd m → m ∈ activePairSlots w) :
    ∀ a ∈ witnessSupport k w, ∃ c ∈ choiceSet k w, a ∈ Fintype.piFinset (slotSet k w c) := by
  intro a ha
  have ha' : inWitnessSupport k w a := by
    unfold witnessSupport at ha
    exact (Finset.mem_filter.mp ha).2
  have hex : ∀ m : Fin 4, ∃ p₄ : Reentry.Prefix4 k,
      (m ∈ activePairSlots w →
        (∀ h₁ : Fin q, w.2.2.1 h₁ = SlotModeV2.pairFst m → a h₁ ∈ w.2.2.2.2.1 m p₄) ∧
        (∀ h₂ : Fin q, w.2.2.1 h₂ = SlotModeV2.pairSnd m → a h₂ ∈ w.2.2.2.2.2 m p₄)) ∧
      (m ∉ activePairSlots w → p₄ = defaultPrefix k w.1) := by
    intro m
    by_cases hm : m ∈ activePairSlots w
    · obtain ⟨p₄, h1, h2⟩ := ha'.2 m hm
      exact ⟨p₄, fun _ => ⟨h1, h2⟩, fun h => (h hm).elim⟩
    · exact ⟨defaultPrefix k w.1, fun h => (hm h).elim, fun _ => rfl⟩
  choose c hc using hex
  refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m hm => (hc m).2 hm⟩, ?_⟩
  rw [Fintype.mem_piFinset]
  intro h
  have hS := ha'.1 h
  rcases hmode : w.2.2.1 h with _ | _ | _ | m | m
  · simp only [slotSet, hmode]
    exact hS (by simp [SlotModeV2.isSingle, SlotModeV2.history, hmode])
  · simp only [slotSet, hmode]
    exact hS (by simp [SlotModeV2.isSingle, SlotModeV2.quiet, hmode])
  · simp only [slotSet, hmode]
    exact hS (by simp [SlotModeV2.isSingle, SlotModeV2.pinned4, hmode])
  · have hm : m ∈ activePairSlots w := by
      simp only [activePairSlots, mem_filter, mem_univ, true_and]
      refine ⟨h, ?_⟩
      show w.2.2.1 h = SlotModeV2.pairFst m
      simpa [SlotModeV2.pairFst] using hmode
    simp only [slotSet, hmode]
    exact ((hc m).1 hm).1 h (by simpa [SlotModeV2.pairFst] using hmode)
  · have hm : m ∈ activePairSlots w := hsnd h m (by simpa [SlotModeV2.pairSnd] using hmode)
    simp only [slotSet, hmode]
    exact ((hc m).1 hm).2 h (by simpa [SlotModeV2.pairSnd] using hmode)

theorem snd_active (k : Fin 3) (q j : ℕ) (s : Mix.State) (w : WitnessV2 k q j)
    (hv : validWitnessV2 k q j s w) (h : Fin q) (m : Fin 4)
    (hmode : w.2.2.1 h = SlotModeV2.pairSnd m) : m ∈ activePairSlots w := by
  have h4 := hv.2.2 m
  dsimp only at h4
  have hh : h ∈ (univ.filter fun h : Fin q => w.2.2.1 h = SlotModeV2.pairSnd m) := by
    simp [hmode]
  rcases h4 with ⟨_, h2⟩ | ⟨_, h₁, h₂, _, hF1, _, _⟩
  · rw [h2] at hh
    simp at hh
  · have h1m : h₁ ∈ (univ.filter fun h : Fin q => w.2.2.1 h = SlotModeV2.pairFst m) := by
      rw [hF1]
      simp
    simp only [activePairSlots, mem_filter, mem_univ, true_and]
    refine ⟨h₁, ?_⟩
    show w.2.2.1 h₁ = SlotModeV2.pairFst m
    exact (mem_filter.mp h1m).2

#print axioms support_cover
#print axioms snd_active
end
end Uniform2754.ChainDetailed.Product
