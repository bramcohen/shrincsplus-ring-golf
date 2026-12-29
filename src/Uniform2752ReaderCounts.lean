import Uniform2752ReaderKeyPrice
import Uniform2752ReaderBill

/-! A local sufficient test for the replica price. On usable copies
measure fees on the replayed suffix and include the signal or a suffix
mark. All other copies have zero suffix charge. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Strong2754.Physical (decoderP)
open _root_.Uniform2752.Reader.Prep

variable {K Z Ω : Type} [Fintype Z] [DecidableEq K] [Fintype Ω] [Nonempty Ω]
    (F : K → Failures) (T : Tags K Z) (Q : ℕ) (z : Option T.B → Slot (Q-2))
    (hu : ∀ k, T.live k → usable (F k))
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)

variable (key : PairGrid Ω → K) (Us : Ω → Prop)
    (fee : PairValues Ω) (η : Ω → Fin (2^128) → Fin (2^128) → Prop)
    (tag : PairGrid Ω → Option T.B) (obs : PairGrid Ω → ReaderAtom (Q-2))

theorem price_from_counts (hq : 4 ≤ Q-2)
    (factor : ∀ i, usable (F (key i)) ↔ Us i.1)
    (off : ∀ ω a b, ¬ Us ω → fee ω a b + ind (η ω a b) = 0)
    (present : ∀ i : PairGrid Ω, Us i.1 → tag i ≠ none)
    (active : ∀ b, ∃ s, (z (some b)).service = some s ∧ s.Four ∧ s.Calm ∧
      ∀ i : PairGrid Ω, Us i.1 → tag i = some b →
        (η i.1 i.2.1 i.2.2 → s.marked (gameAt F T Q z hu b) (obs i)) ∧
        fee i.1 i.2.1 i.2.2 ≤ s.rateSum (gameAt F T Q z hu b) (obs i))
    (count : ∀ k, usable (F k) → ∀ b y,
      let ids := univ.filter (fun i => key i = k)
      (((ids.filter fun i => tag i = some b).filter fun i => obs i = y).card : ℝ≥0∞) ≤
      (ids.card : ℝ≥0∞) * castQ ((T.xi k).wt (some b)) *
        Pr[= y | atomLaw (Q-2) (gameAt F T Q z hu b) (optionsAt F T Q z b)]) (k : K) :
    let ids := univ.filter (fun i => key i = k)
    (∑ i ∈ ids, castQ (addLaunch Us (fun ω a b => fee ω a b + ind (η ω a b))
      i.1 i.2.1 i.2.2)) ≤ (ids.card : ℝ≥0∞) *
        T.amount (fun k => usable (F k)) (tagValue F T Q z hu) k := by
  let ids := univ.filter (fun i => key i = k)
  have same (i) (hi : i ∈ ids) : usable (F k) ↔ Us i.1 := by
    rw [← (mem_filter.mp hi).2]
    exact factor i
  refine key_price F T Q z hu k ids tag obs
    (fun i => castQ (addLaunch Us (fun ω a b => fee ω a b + ind (η ω a b))
      i.1 i.2.1 i.2.2)) hq ?_ ?_ ?_ (count k)
  · intro h i hi
    have no := mt (same i hi).mpr h
    simp only [addLaunch, if_neg no, off _ _ _ no, add_zero]
    simp [castQ]
  · exact fun h i hi => present i ((same i hi).mp h)
  intro hk b
  obtain ⟨s, hs, four, calm, price⟩ := active b
  refine ⟨s, hs, four, calm, ?_⟩
  intro i hi hit
  have u := (same i hi).mp hk
  obtain ⟨flag, cost⟩ := price i u hit
  simp only [addLaunch, if_pos u]
  exact s.charge_bill _ _ flag cost

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
