import Uniform2752FinalPCstDefsV2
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
    exact ⟨h, mem_filter.mpr ⟨mem_univ _, by simpa [SlotModeV2.pairFst] using hmode⟩⟩
   simp only [slotSet, hmode]
   exact ((hc m).1 hm).1 h (by simpa [SlotModeV2.pairFst] using hmode)
 · have hm : m ∈ activePairSlots w := hsnd h m (by simpa [SlotModeV2.pairSnd] using hmode)
   simp only [slotSet, hmode]
   exact ((hc m).1 hm).2 h (by simpa [SlotModeV2.pairSnd] using hmode)
#print axioms support_cover
end
end Uniform2754.ChainDetailed.Product
