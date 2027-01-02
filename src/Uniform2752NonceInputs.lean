import Uniform2752NonceRecords
import Uniform2752NonceGrid

/-! Supply the two local fields used in the marker proof. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Uniform2752.Reader.PM
open Short2755.Primary.RootGame.FitsCert (P)
set_option autoImplicit false
noncomputable section
variable {M A : Type} {N : ℕ}

structure LaunchInputs (d : RealData M A) (place : M → P) : Prop where
  -- A5 visit trace (astra-w19), R9a paid scan (astra-w18).
  trace : ∀ p i, i < d.stop p → d.deleted p i → d.externalAsk p i
  -- Q.isQ at all five genuine addresses (astra-w23).
  first : ∀ p i, i < d.stop p → d.deleted p i → d.externalAsk p i →
    (∀ j < i, ¬ d.deleted p j) → Physical.FirstAsk (place p) (d.released p i) (d.input p i)
  -- ReaderGrantClosure2752 (astra-w16).
  grantLocality : ∀ p i, i < d.stop p → ¬ d.released p i
  clear : ∀ p i, i < d.stop p → ¬ d.input p i
  init : ∀ p, d.path p false 0 = d.path p true 0
  step : ∀ p i, i < d.stop p → d.path p false i = d.path p true i → ¬ d.deleted p i →
    d.path p false (i+1) = d.path p true (i+1)
  -- R9a launch and payment (astra-w18), using the bounded ordinals in ord.
  payment : ∀ p, d.path p false (d.stop p) = d.path p true (d.stop p) →
    d.atCall (d.ord p) = some p

theorem LaunchInputs.real {d : RealData M A} {place : M → P}
    (r : LaunchInputs d place) : RealFacts d :=
  ⟨r.trace,gateCoverage d place r.trace r.first r.grantLocality r.clear,
    r.grantLocality,r.clear,r.init,r.step,r.payment⟩

structure ServiceInputs (d : RealData M A) (s : ServiceData M N) (place : M → P)
    (records : ∀ p, RecordTests (place p)) : Prop where
  init : ∀ p, s.agree p 0
  -- Local record recovery under deletion (astra-w23).
  clear : ∀ p u, u < (s.atSign p).val → s.agree p u → s.fresh p u →
    ¬ (records p).before u
  classify : ∀ p u, u < (s.atSign p).val → s.agree p u → s.fresh p u →
    s.input p u → s.hit p u ∨ (records p).after u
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

theorem ServiceInputs.service {d : RealData M A} {s : ServiceData M N} {place : M → P}
    {records : ∀ p, RecordTests (place p)}
    (r : ServiceInputs d s place records) : ServiceFacts d s :=
  ⟨r.init,localRecordRecovery s place records r.clear r.classify,r.writer,
    r.coupled,r.other,r.apart,r.ordinal,r.padding,r.middle⟩

#print axioms LaunchInputs.real
#print axioms ServiceInputs.service
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
