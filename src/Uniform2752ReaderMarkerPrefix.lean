import Uniform2752PlayerPathReal

/-! Transfer each witnessed first marker to the same physical execution,
including on extensions that fail usability. See ReaderMarker2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Marker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 2000

abbrev Sign := Fin (2^40)
abbrev Position := Sign × Fin 26

structure Machine (Z S Q A P : Type) where
  initial : Z → S
  request : S → Option Q
  answer : Z → Q → A
  advance : S → Option A → S
  stamp : S → Option (Position × P)

variable {Z S Q A P : Type} (m : Machine Z S Q A P)

namespace Machine

def run (z : Z) : ℕ → S
  | 0 => m.initial z
  | i+1 => m.advance (run z i) ((m.request (run z i)).map (m.answer z))

def Avoid (w : Z) (deleted : Q → Prop) (n : ℕ) : Prop :=
  ∀ i < n, ∀ q, m.request (m.run w i) = some q → ¬ deleted q

theorem same_prefix {w z : Z} {deleted : Q → Prop} {n : ℕ}
    (start : m.initial w = m.initial z)
    (agree : ∀ q, ¬ deleted q → m.answer w q = m.answer z q)
    (safe : m.Avoid w deleted n) : ∀ i ≤ n, m.run w i = m.run z i := by
  intro i
  induction i with
  | zero => exact fun _ => start
  | succ i ih =>
    intro h
    rw [run,run,← ih (by omega)]
    cases eq : m.request (m.run w i) with
    | none => rfl
    | some q =>
      simp only [Option.map_some,agree q (safe i h q eq)]

def Occurs (z : Z) (p : P) (k : Position) : Prop :=
  ∃ n, m.stamp (m.run z n) = some (k,p)

def Unique (z : Z) : Prop :=
  ∀ p r k, m.Occurs z p k → m.Occurs z r k → p = r

variable {T : P → Type} (proj : ∀ p, Z → T p) (deleted : P → Q → Prop)
    (supports : P → Z → Prop)

def Witness (p : P) (t : T p) : Prop :=
  ∃ w, supports p w ∧ proj p w = t

structure Transfer : Prop where
  initial_eq : ∀ p w z, proj p w = proj p z → m.initial w = m.initial z
  answer_eq : ∀ p w z, proj p w = proj p z → ∀ q, ¬ deleted p q → m.answer w q = m.answer z q
  first : ∀ p w, supports p w → ∃ n k,
    m.Avoid w (deleted p) n ∧ m.stamp (m.run w n) = some (k,p)
  unique : ∀ z, m.Unique z

theorem transfer (h : m.Transfer proj deleted supports) (z : Z) (p : P)
    (witness : Witness proj supports p (proj p z)) :
    ∃ w n k, supports p w ∧ proj p w = proj p z ∧ m.Avoid w (deleted p) n ∧
      m.stamp (m.run w n) = some (k,p) ∧
      (∀ i ≤ n, m.run w i = m.run z i) ∧ m.Occurs z p k := by
  obtain ⟨w,hw,eq⟩ := witness
  obtain ⟨n,k,safe,tag⟩ := h.first p w hw
  have e := m.same_prefix (h.initial_eq p w z eq) (h.answer_eq p w z eq) safe
  exact ⟨w,n,k,hw,eq,safe,tag,e,n,by rw [← e n le_rfl]; exact tag⟩

theorem cap [Fintype P] (h : m.Transfer proj deleted supports) (z : Z)
    [DecidablePred (fun p => Witness proj supports p (proj p z))] :
    Fintype.card {p // Witness proj supports p (proj p z)} ≤ 26 * 2^40 := by
  have ex (p : {p // Witness proj supports p (proj p z)}) : ∃ k, m.Occurs z p.val k := by
    obtain ⟨_,_,k,_,_,_,_,_,occ⟩ := m.transfer proj deleted supports h z p.val p.property
    exact ⟨k,occ⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro p r eq
    exact Subtype.ext (h.unique z _ _ _ (hf p) (eq.symm ▸ hf r))
  have bound := Fintype.card_le_of_injective f inj
  have size (n : ℕ) : Fintype.card (Fin n × Fin 26) = 26 * n := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm n 26]
  exact bound.trans (size (2^40)).le

end Machine
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Marker
