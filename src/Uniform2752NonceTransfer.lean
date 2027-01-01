import Uniform2752NonceRisk
import Uniform2752NonceReplay
import Uniform2752NonceSlots

/-! From local replay hypotheses to the summed marker input at 297b9de89. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

variable {P : Type} {N : ℕ}

/-- Each index is a marked place with a chosen clear witness. Path false is
the witness. Path true is the common real completion, observed at that place. -/
structure RealData (P A : Type) where
  ord : P → Fin (2^40) × Fin 15
  stop : P → ℕ
  path : P → Bool → ℕ → A
  deleted : P → ℕ → Prop
  externalAsk : P → ℕ → Prop
  released : P → ℕ → Prop
  input : P → ℕ → Prop
  atCall : Fin (2^40) × Fin 15 → Option P

structure RealFacts {A : Type} (d : RealData P A) : Prop where
  -- A5 visit trace (astra-w19), R9a paid scan (astra-w18).
  trace : ∀ p i, i < d.stop p → d.deleted p i → d.externalAsk p i
  -- Q.isQ at all five genuine addresses (astra-w23).
  gateCoverage : ∀ p i, i < d.stop p → d.deleted p i → d.externalAsk p i →
    ¬ d.released p i → d.input p i
  -- ReaderGrantClosure2752 (astra-w16).
  grantLocality : ∀ p i, i < d.stop p → ¬ d.released p i
  clear : ∀ p i, i < d.stop p → ¬ d.input p i
  init : ∀ p, d.path p false 0 = d.path p true 0
  step : ∀ p i, i < d.stop p → d.path p false i = d.path p true i → ¬ d.deleted p i →
    d.path p false (i+1) = d.path p true (i+1)
  -- R9a launch and payment (astra-w18), using the bounded ordinals in ord.
  payment : ∀ p, d.path p false (d.stop p) = d.path p true (d.stop p) →
    d.atCall (d.ord p) = some p

theorem distinct {A : Type} {d : RealData P A} (r : RealFacts d) : Function.Injective d.ord := by
  apply ordinalInj d.ord d.atCall
  intro p
  exact r.payment p (throughLaunch false true (d.stop p) (d.path p)
    (d.deleted p) (d.externalAsk p) (d.released p) (d.input p)
    (r.trace p) (r.gateCoverage p) (r.grantLocality p) (r.clear p)
    (r.init p) (r.step p) _ le_rfl)

structure ServiceData (P : Type) (N : ℕ) where
  star : Fin N → Prop
  sign : Fin N → Prop
  mid : Fin N → Prop
  decode : Fin N → Option P
  atSign : P → Fin N
  agree : P → ℕ → Prop
  isSign : P → ℕ → Prop
  fresh : P → ℕ → Prop
  input : P → ℕ → Prop
  hit : P → ℕ → Prop

structure ServiceFacts {A : Type} (d : RealData P A) (s : ServiceData P N) : Prop where
  init : ∀ p, s.agree p 0
  -- Local record recovery under deletion (astra-w23).
  localRecordRecovery : ∀ p u, u < (s.atSign p).val → s.agree p u → s.fresh p u →
    s.input p u → s.hit p u
  -- Per-invocation writer (R9a astra-w18, exclusion astra-w17, Fields astra-w21,
  -- producer worker 12, selected witness and cap bridge astra-w16).
  writer : ∀ p u, u < (s.atSign p).val → s.agree p u → s.isSign p u → s.agree p (u+1)
  coupled : ∀ p u, u < (s.atSign p).val → s.agree p u → s.fresh p u →
    ¬ s.input p u → s.agree p (u+1)
  other : ∀ p u, u < (s.atSign p).val → s.agree p u → ¬ s.isSign p u →
    ¬ s.fresh p u → s.agree p (u+1)
  apart : ∀ i, s.sign i → ¬ s.star i
  ordinal : ∀ p q, s.atSign p = s.atSign q → (d.ord p).1 = (d.ord q).1
  padding : ∀ p, (∀ u ≤ (s.atSign p).val, s.agree p u) → Paid s.star s.sign (s.atSign p)
  middle : ∀ p u, u < (s.atSign p).val → s.hit p u → (∀ j ≤ u, s.agree p j) →
    ∀ h : u < N, s.mid ⟨u,h⟩ ∧ s.decode ⟨u,h⟩ = some p

theorem onBound [Fintype P] {A : Type} {d : RealData P A} {s : ServiceData P N}
    (r : RealFacts d) (f : ServiceFacts d s) :
    119808 * (Fintype.card P : ℚ) ≤ (Fintype.card {i // s.star i} : ℚ) +
      119808 * (Fintype.card {i // s.mid i} : ℚ) := by
  apply charge s.star s.sign s.mid s.decode s.atSign (fun p => (d.ord p).2) f.apart
  · exact fun p q e h => distinct r (Prod.ext (f.ordinal p q e) h)
  intro p
  rcases untilMid (s.atSign p).val (s.agree p) (s.isSign p) (s.fresh p) (s.input p)
    (s.hit p) (f.init p) (f.localRecordRecovery p) (f.writer p) (f.coupled p) (f.other p)
    with ok | ⟨u,lt,m,a⟩
  · exact Or.inl (f.padding p ok)
  · have h := lt.trans (s.atSign p).isLt
    exact Or.inr ⟨⟨u,h⟩,f.middle p u lt m a h⟩

theorem offBound [Fintype P] {A : Type} {d : RealData P A} (r : RealFacts d) :
    (Fintype.card P : ℚ) ≤ 26 * 2^40 := by
  have h := Fintype.card_le_of_injective d.ord (distinct r)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  exact_mod_cast (show Fintype.card P ≤ 26 * 2^40 by omega)

#print axioms distinct
#print axioms onBound
#print axioms offBound
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
