import Uniform2752ReaderMarkerPrefix

/-! Compare prefixes only to the start of the sign containing the
marker. At any earlier tick the comparison can stop at a paid hit. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Marker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {Z S Q A P : Type} {N : ℕ}

structure Slots (P : Type) (N : ℕ) where
  mid : Fin N → Option P
  star : Fin N → Prop
  reached : Sign → Prop
  start : Sign → ℕ
  fits : ∀ r, reached r → start r + 3115008 ≤ N
  ordered : ∀ r s, reached r → reached s → r < s → start r + 3115008 ≤ start s
  block : ∀ r, reached r → ∀ i : Fin N,
    start r ≤ i.val → i.val < start r + 3115008 → star i

def Slots.Hit (d : Slots P N) (p : P) : Prop := ∃ i, d.mid i = some p

/-- The service slot can stay put or move past many inserted queries
on a single physical transition. -/
structure Compare (d : Slots P N) (p : P) (r : Sign) (n : ℕ) : Prop where
  simulation : ∃ (stop : ℕ) (rel : ℕ → ℕ → Prop), stop ≤ n ∧ rel 0 0 ∧
    (∀ i < stop, ∀ j, rel i j → d.Hit p ∨ ∃ k ≥ j, rel (i+1) k) ∧
    (∀ j, rel stop j → d.reached r)

theorem Compare.paid {d : Slots P N} {p : P} {r : Sign} {n : ℕ}
    (h : Compare d p r n) : d.Hit p ∨ d.reached r := by
  obtain ⟨stop,rel,_,initial,next,done⟩ := h.simulation
  by_cases hit : d.Hit p
  · exact Or.inl hit
  have step (i : ℕ) (hi : i ≤ stop) : ∃ j, rel i j := by
    induction i with
    | zero => exact ⟨0,initial⟩
    | succ i ih =>
      obtain ⟨j,hj⟩ := ih (by omega)
      obtain ⟨k,_,hk⟩ := (next i hi j hj).resolve_left hit
      exact ⟨k,hk⟩
  obtain ⟨j,hj⟩ := step stop le_rfl
  exact Or.inr (done j hj)

namespace Machine

variable (m : Machine Z S Q A P) {T : P → Type} (proj : ∀ p, Z → T p)
    (deleted : P → Q → Prop) (supports : P → Z → Prop) (z : Z) (d : Slots P N)

def Simulates : Prop :=
  ∀ p w n k, supports p w → proj p w = proj p z → m.Avoid w (deleted p) n →
    m.stamp (m.run w n) = some (k,p) →
    (∀ i ≤ n, m.run w i = m.run z i) → d.Hit p ∨ d.reached k.1

theorem charge (h : m.Transfer proj deleted supports) (sim : m.Simulates proj deleted supports z d)
    (p : P) (hw : Witness proj supports p (proj p z)) :
    d.Hit p ∨ ∃ k, m.Occurs z p k ∧ d.reached k.1 := by
  obtain ⟨w,n,k,supp,eq,safe,tag,pre,occ⟩ := m.transfer proj deleted supports h z p hw
  rcases sim p w n k supp eq safe tag pre with hit | paid
  · exact Or.inl hit
  · exact Or.inr ⟨k,occ,paid⟩

end Machine
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Marker
