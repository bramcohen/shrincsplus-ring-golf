import Uniform2752ReaderSource
import Uniform2752ReaderBill

/-!
# Entry 35 (`1.1.1.13.2.2`): `SuffixGridSource`

Direct source charge on the grid without a launch term (`SuffixSource2752.md`).
-/

set_option autoImplicit false

open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Uniform2752.Reader.Prep
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
open scoped ENNReal Classical

noncomputable section

private theorem ind_pay {P H : Prop} [Decidable H] (h : P → H) :
    castQ (ind P) ≤ if H then 1 else 0 := by
  by_cases hp : P
  · simp [castQ, ind, hp, h hp]
  · simp [castQ, ind, hp]

private theorem suffix_bill {q : ℕ} (s : ServiceTag q)
    (g : Game Answer) (u : ReaderAtom q) :
    castQ (s.rateSum g u + ind (s.marked g u)) ≤ s.bill g u := by
  have fee : castQ (s.rateSum g u) ≤ s.suffixFee u.2.2 (s.cleanCore g u) :=
    cast_sum_le (fun j : Fin (q-4) =>
      (s.tick u.2.2 (s.cleanCore g u) (Suffix.idx j)).rate.fee) Finset.univ
  have flag : s.marked g u →
      signal g (s.terminalCore g u) ∨ s.suffixHit u.2.2 (s.cleanCore g u) := id
  rw [add_comm]
  exact (castQ_subadd _ _).trans (add_le_add (ind_pay flag) fee)

section
variable {K Z Ω : Type} [Fintype Z] [DecidableEq K] [Fintype Ω] [Nonempty Ω]
    (F : K → Failures) (T : Tags K Z) (Q : ℕ) (z : Option T.B → Slot (Q-2))
    (hu : ∀ k, T.live k → usable (F k))
    (tag : PairGrid Ω → Option T.B) (obs : PairGrid Ω → ReaderAtom (Q-2))
    (service : T.B → ServiceTag (Q-2))

def sourceFee : PairValues Ω := fun ω a r =>
  let i : PairGrid Ω := (ω, a, r)
  match tag i with
  | none => 0
  | some b => (service b).rateSum (gameAt F T Q z hu b) (obs i)

def sourceMark (ω : Ω) (a r : Fin (2^128)) : Prop :=
  let i : PairGrid Ω := (ω, a, r)
  match tag i with
  | none => False
  | some b => (service b).marked (gameAt F T Q z hu b) (obs i)

theorem Ready2752.SuffixGridSource.checked
    (ready : ∀ b, (z (some b)).service = some (service b) ∧ (service b).Calm)
    (count : ∀ b y,
      castQ ((((univ.filter fun i => tag i = some b).filter fun i => obs i = y).card : ℚ) /
        ((Fintype.card Ω : ℚ) * (2^128 * 2^128))) ≤
      castQ (T.w b) * Pr[= y | atomLaw (Q-2) (gameAt F T Q z hu b) (optionsAt F T Q z b)]) :
    castQ (gridMean (fun ω a r =>
      sourceFee F T Q z hu tag obs service ω a r +
      ind (sourceMark F T Q z hu tag obs service ω a r))) ≤
      ∑ b, castQ (T.w b) * restAt F T Q z hu b := by
  refine source_counts F T Q z hu tag obs
    (fun ω a r => sourceFee F T Q z hu tag obs service ω a r +
      ind (sourceMark F T Q z hu tag obs service ω a r)) ?_ ?_ count
  · rintro ⟨ω, a, r⟩ hnone
    simp [sourceFee, sourceMark, hnone, ind]
  · intro b
    refine ⟨service b, (ready b).1, (ready b).2, ?_⟩
    rintro ⟨ω, a, r⟩ hsome
    simp only [sourceFee, sourceMark, hsome]
    exact suffix_bill (service b) (gameAt F T Q z hu b) (obs (ω, a, r))

end

#print axioms Ready2752.SuffixGridSource.checked

end
