import Uniform2752FinalPCstDefsV2
namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact
open scoped Classical BigOperators NNRat
set_option autoImplicit false
noncomputable section
variable {k : Fin 3} {q j : ℕ}
def firstSlots (w : WitnessV2 k q j) (m : Fin 4) : Finset (Fin q) :=
 univ.filter fun h : Fin q => w.2.2.1 h = SlotModeV2.pairFst m
def secondSlots (w : WitnessV2 k q j) (m : Fin 4) : Finset (Fin q) :=
 univ.filter fun h : Fin q => w.2.2.1 h = SlotModeV2.pairSnd m
def PairShape (w : WitnessV2 k q j) : Prop :=
 ∀ m : Fin 4, (firstSlots w m = ∅ ∧ secondSlots w m = ∅) ∨
   ∃ h₁ h₂ : Fin q, h₁ ≠ h₂ ∧ firstSlots w m = {h₁} ∧ secondSlots w m = {h₂}
theorem pairShape_of_valid {s : Mix.State} {w : WitnessV2 k q j}
  (hw : validWitnessV2 k q j s w) : PairShape w := by
 obtain ⟨_, _, hpair⟩ := hw
 intro m
 rcases hpair m with h | ⟨_, h₁, h₂, hne, e1, e2, _⟩
 · exact Or.inl h
 · exact Or.inr ⟨h₁, h₂, hne, e1, e2⟩
theorem mem_active (w : WitnessV2 k q j) (m : Fin 4) :
  m ∈ activePairSlots w ↔ (firstSlots w m).Nonempty := by
 simp only [activePairSlots, firstSlots, mem_filter, mem_univ, true_and]
theorem mem_first (w : WitnessV2 k q j) (m : Fin 4) (h : Fin q) :
  h ∈ firstSlots w m ↔ w.2.2.1 h = SlotModeV2.pairFst m := by
 simp [firstSlots]
theorem mem_second (w : WitnessV2 k q j) (m : Fin 4) (h : Fin q) :
  h ∈ secondSlots w m ↔ w.2.2.1 h = SlotModeV2.pairSnd m := by
 simp [secondSlots]
theorem pair_slots (hq : 0 < q) (w : WitnessV2 k q j) (hw : PairShape w) :
  ∃ h1 h2 : Fin 4 → Fin q,
    (∀ m ∈ activePairSlots w, w.2.2.1 (h1 m) = SlotModeV2.pairFst m) ∧
    (∀ m ∈ activePairSlots w, w.2.2.1 (h2 m) = SlotModeV2.pairSnd m) ∧
    (∀ h m, w.2.2.1 h = SlotModeV2.pairFst m → m ∈ activePairSlots w ∧ h = h1 m) ∧
    (∀ h m, w.2.2.1 h = SlotModeV2.pairSnd m → m ∈ activePairSlots w ∧ h = h2 m) := by
 have ex : ∀ m, ∃ p : Fin q × Fin q, (firstSlots w m = ∅ ∧ secondSlots w m = ∅) ∨
   (firstSlots w m = {p.1} ∧ secondSlots w m = {p.2}) := by
  intro m
  rcases hw m with h | ⟨a, b, _, e1, e2⟩
  · exact ⟨(⟨0, hq⟩, ⟨0, hq⟩), Or.inl h⟩
  · exact ⟨(a, b), Or.inr ⟨e1, e2⟩⟩
 choose P hP using ex
 refine ⟨fun m => (P m).1, fun m => (P m).2, ?_, ?_, ?_, ?_⟩
 · intro m hm
   have ne := (mem_active w m).mp hm
   rcases hP m with ⟨e1, _⟩ | ⟨e1, _⟩
   · rw [e1] at ne; exact absurd ne (by simp)
   · exact (mem_first w m _).mp (by rw [e1]; exact mem_singleton_self _)
 · intro m hm
   have ne := (mem_active w m).mp hm
   rcases hP m with ⟨e1, _⟩ | ⟨_, e2⟩
   · rw [e1] at ne; exact absurd ne (by simp)
   · exact (mem_second w m _).mp (by rw [e2]; exact mem_singleton_self _)
 · intro h m e
   have mem := (mem_first w m h).mpr e
   refine ⟨(mem_active w m).mpr ⟨h, mem⟩, ?_⟩
   rcases hP m with ⟨e1, _⟩ | ⟨e1, _⟩
   · rw [e1] at mem; exact absurd mem (by simp)
   · rw [e1] at mem; exact mem_singleton.mp mem
 · intro h m e
   have mem := (mem_second w m h).mpr e
   rcases hP m with ⟨_, e2⟩ | ⟨e1, e2⟩
   · rw [e2] at mem; exact absurd mem (by simp)
   · refine ⟨(mem_active w m).mpr ⟨(P m).1, by rw [e1]; exact mem_singleton_self _⟩, ?_⟩
     rw [e2] at mem; exact mem_singleton.mp mem
theorem pair_slots_of_valid (hq : 0 < q) {s : Mix.State} (w : WitnessV2 k q j)
  (hw : validWitnessV2 k q j s w) :
  ∃ h1 h2 : Fin 4 → Fin q,
    (∀ m ∈ activePairSlots w, w.2.2.1 (h1 m) = SlotModeV2.pairFst m) ∧
    (∀ m ∈ activePairSlots w, w.2.2.1 (h2 m) = SlotModeV2.pairSnd m) ∧
    (∀ h m, w.2.2.1 h = SlotModeV2.pairFst m → m ∈ activePairSlots w ∧ h = h1 m) ∧
    (∀ h m, w.2.2.1 h = SlotModeV2.pairSnd m → m ∈ activePairSlots w ∧ h = h2 m) :=
 pair_slots hq w (pairShape_of_valid hw)
#print axioms pair_slots
#print axioms pair_slots_of_valid
end
end Uniform2754.ChainDetailed.Product
