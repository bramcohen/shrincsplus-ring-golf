import Uniform2752ReaderMarkerService
import Uniform2752ReaderPopulationSlots

/-! Construct the two embeddings in Population.slot_count using
decoded hit slots and ordered blocks in a single service execution. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Marker
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 2000

variable {Z S Q A P : Type} {N : ℕ}

namespace Slots

variable (d : Slots P N)

abbrev Middle := {i // d.mid i ≠ none}
abbrev Reached := {r // d.reached r}
abbrev Stars := {i // d.star i}
abbrev Target := d.Middle ⊕ (d.Reached × Fin 26)

def pad (a : d.Reached × Fin 3115008) : d.Stars := by
  have h := d.fits a.1.val a.1.property
  let i : Fin N := ⟨d.start a.1.val + a.2.val, by omega⟩
  exact ⟨i,d.block a.1.val a.1.property i (by dsimp [i]; omega) (by dsimp [i]; omega)⟩

theorem pad_injective : Function.Injective d.pad := by
  intro a b e
  have eq : d.start a.1.val + a.2.val = d.start b.1.val + b.2.val :=
    congrArg (fun x : d.Stars => x.val.val) e
  have same : a.1.val = b.1.val := by
    rcases lt_trichotomy a.1.val b.1.val with lt | h | gt
    · have := d.ordered _ _ a.1.property b.1.property lt
      omega
    · exact h
    · have := d.ordered _ _ b.1.property a.1.property gt
      omega
  rw [same] at eq
  exact Prod.ext (Subtype.ext same) (Fin.ext (Nat.add_left_cancel eq))

end Slots

namespace Machine

variable (m : Machine Z S Q A P) {T : P → Type} (proj : ∀ p, Z → T p)
    (deleted : P → Q → Prop) (supports : P → Z → Prop) (z : Z) (d : Slots P N)

def Pays (p : P) : d.Target → Prop
  | .inl i => d.mid i.val = some p
  | .inr a => m.Occurs z p (a.1.val,a.2)

theorem allocation (h : m.Transfer proj deleted supports) (sim : m.Simulates proj deleted supports z d) :
    Nonempty ({p // Witness proj supports p (proj p z)} ↪ d.Target) := by
  have ex (p : {p // Witness proj supports p (proj p z)}) :
      ∃ a, m.Pays z d p.val a := by
    rcases m.charge proj deleted supports z d h sim p.val p.property with ⟨i,eq⟩ | ⟨k,occ,paid⟩
    · exact ⟨.inl ⟨i,by rw [eq]; exact Option.some_ne_none _⟩,eq⟩
    · exact ⟨.inr (⟨k.1,paid⟩,k.2),occ⟩
  choose f hf using ex
  refine ⟨⟨f,fun p q eq => Subtype.ext ?_⟩⟩
  have hp := hf p
  have hq := hf q
  rw [eq] at hp
  cases e : f q with
  | inl i =>
    rw [e,Pays] at hp hq
    exact Option.some.inj (hp.symm.trans hq)
  | inr a =>
    rw [e,Pays] at hp hq
    exact h.unique z _ _ _ hp hq

theorem usable [Fintype P] (h : m.Transfer proj deleted supports)
    (sim : m.Simulates proj deleted supports z d) :
    119808 * (Fintype.card {p // Witness proj supports p (proj p z)} : ℚ) ≤
      Fintype.card d.Stars + 119808 * (Fintype.card d.Middle : ℚ) := by
  obtain ⟨f⟩ := m.allocation proj deleted supports z d h sim
  exact Population.slot_count f ⟨d.pad,d.pad_injective⟩

end Machine
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Marker
