import Uniform2752NonceAssembly

/-! First equality is a pathwise cover. No probability law is conditioned
on the absence of previous equalities. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

variable {V C : Type} [Fintype V] [Fintype C]

/-- At index zero the labels are the degree-seven outputs. A coincident
input at a half pair is already a quarter-zero equality. -/
structure Chains (C V : Type) where
  quarter : C → Prop
  equal : C → ℕ → V → Prop
  different : C → V → Prop
  side : ∀ c v, ¬ quarter c → ¬ different c v → ∃ q, quarter q ∧ equal q 7 v

def firstTest (d : Chains C V) (t : C × Fin 8) (v : V) : Prop :=
  d.equal t.1 t.2.val v ∧
    (if t.2.val = 0 then d.quarter t.1 ∨ d.different t.1 v else
      ¬ d.equal t.1 (t.2.val-1) v)

theorem descend (d : Chains C V) (c : C) (v : V)
    (base : d.quarter c ∨ d.different c v) (i : ℕ) (hi : i < 8) (eq : d.equal c i v) :
    ∃ t, firstTest d t v := by
  induction i with
  | zero => exact ⟨(c,⟨0,hi⟩),eq,by simpa using base⟩
  | succ i ih =>
    by_cases e : d.equal c i v
    · exact ih (by omega) e
    · exact ⟨(c,⟨i+1,hi⟩),eq,by simpa using e⟩

theorem firstCover (d : Chains C V) (c : C) (v : V) (i : ℕ) (hi : i < 8)
    (eq : d.equal c i v) : ∃ t, firstTest d t v := by
  by_cases b : d.quarter c ∨ d.different c v
  · exact descend d c v b i hi eq
  obtain ⟨q,hq,h⟩ := d.side c v (fun a => b (.inl a)) (fun a => b (.inr a))
  exact descend d q v (.inl hq) 7 (by decide) h

theorem chainBound (d : Chains C V) (rep : V → Prop)
    (cover : ∀ v, rep v → ∃ c i, i < 8 ∧ d.equal c i v)
    (size : Fintype.card C ≤ 14976)
    (price : C × Fin 8 → ℝ)
    (counts : ∀ t, ((univ.filter (firstTest d t)).card : ℝ) ≤ Fintype.card V * price t)
    (bound : ∀ t, price t ≤ fee) :
    (∑ v, ind (rep v)) ≤ Fintype.card V * (119808 * Short2755.Windows.floorQ : ℚ) := by
  apply goodMap rep (firstTest d)
  · rw [Fintype.card_prod, Fintype.card_fin]
    omega
  · intro v h
    obtain ⟨c,i,hi,e⟩ := cover v h
    exact firstCover d c v i hi e
  · exact fun t => firstComparison _ _ (counts t) (bound t)

#print axioms descend
#print axioms firstCover
#print axioms chainBound
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
