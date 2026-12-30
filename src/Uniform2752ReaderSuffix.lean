import Uniform2752ReaderReplay

/-! Exact suffix choices after the four launch steps. Both the budget
balance and the action memory are carried across the change of clocks.
The signal is always evaluated on the original terminal core. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option exponentiation.threshold 10000
open _root_.Alias29.U2754.Digest (Answer)
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB
open Channel

namespace Suffix
variable {q : ℕ}

def idx (i : Fin (q-4)) : Fin q := ⟨4+i.val, by omega⟩

theorem sum_tail {M : Type} [AddCommMonoid M] (f : Fin q → M) :
    (∑ i ∈ univ.filter (fun i : Fin q => ¬i.val < 4), f i) =
    ∑ j : Fin (q-4), f (idx j) := by
  symm
  refine sum_bij (fun i _ => idx (q := q) i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _, by simp only [idx]; omega⟩
  · intro i _ j _ e
    have h := congrArg (fun r : Fin q => r.val) e
    simp only [idx] at h
    exact Fin.ext (by omega)
  · intro j hj
    have he := (mem_filter.mp hj).2
    exact ⟨⟨j.val - 4, by omega⟩, mem_univ _, Fin.ext (by simp only [idx]; omega)⟩

variable {sz : ShrincsGolf.Sizes} {I M : Type} (P : ExtPolicy sz I M)
    (d : Tape q) (v : Fin q → Snapshot sz I)

def advance (m : M × ℕ) (i : Fin q) :=
  let c := P.choose m.1 m.2 (v i)
  (c.next (d i), m.2+1-c.rate.k)

def state := stepState P d v P.initMem 0

theorem state_next (i : Fin q) :
    state P d v (i.val+1) = advance P d v (state P d v i.val) i := by
  unfold state
  rw [stepState, dif_pos i.isLt]
  rfl

def tailTape (d : Tape q) : Uniform2754.Compiler.Tape (q-4) := fun j => d (idx j)

def tailView (v : Fin q → Snapshot sz I) : Fin (q-4) → Snapshot sz I := fun j => v (idx j)

theorem state_tail (start : state P d v 4 = (P.initMem,0))
    (j : ℕ) (hj : j ≤ q-4) :
    state P d v (4+j) = state P (tailTape d) (tailView v) j := by
  induction j with
  | zero => exact start
  | succ j ih =>
    let i : Fin (q-4) := ⟨j, hj⟩
    rw [Nat.add_succ]
    exact (state_next P d v (idx i)).trans
      ((congrArg (fun m => advance P d v m (idx i)) (ih (Nat.le_of_lt hj))).trans
        (state_next P (tailTape d) (tailView v) i).symm)

theorem choice_tail (start : state P d v 4 = (P.initMem,0)) (i : Fin (q-4)) :
    traceChoices P q d v P.initMem 0 (idx i) =
    traceChoices P (q-4) (tailTape d) (tailView v) P.initMem 0 i :=
  congrArg (fun m : M × ℕ => P.choose m.1 m.2 (v (idx i)))
    (state_tail P d v start i.val i.isLt.le)

theorem state_four (hq : 4 ≤ q)
    (free : ∀ i : Fin q, i.val < 4 →
      advance P d v (P.initMem,0) i = (P.initMem,0)) :
    state P d v 4 = (P.initMem,0) := by
  suffices ∀ n : ℕ, n ≤ 4 → state P d v n = (P.initMem,0) from this 4 le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin q := ⟨n, hn.trans hq⟩
    exact (state_next P d v i).trans
      ((congrArg (fun m => advance P d v m i) (ih (Nat.le_of_lt hn))).trans (free i hn))

end Suffix

namespace ServiceTag
open Suffix
variable {q : ℕ} (s : ServiceTag q) (d : Tape q) (c : CoreState)

def launches := revisedExt s.policy s.pg (s.channels d) c q

def tick (i : Fin q) :=
  traceChoices s.policy q d (s.launches d c) s.policy.initMem 0 i

def suffixFee := ∑ j : Fin (q-4), castQ (s.tick d c (idx j)).rate.fee

def suffixHit := ∃ j : Fin (q-4), (s.tick d c (idx j)).mark (d (idx j))

theorem fee_suffix : (s.restReward d).fee c = s.suffixFee d c :=
  sum_tail (s.feeAtCore d c)

theorem hit_suffix (silent : ∀ i : Fin q, i.val < 4 → ¬(s.tick d c i).mark (d i)) :
    (s.restReward d).hit c ↔ s.suffixHit d c := by
  constructor
  · rintro ⟨i,h⟩
    have hi : ¬i.val < 4 := fun lt => silent i lt h
    let j : Fin (q-4) := ⟨i.val-4, by omega⟩
    have e : idx j = i := Fin.ext (by simp only [idx, j]; omega)
    exact ⟨j, by rw [e]; exact h⟩
  · rintro ⟨j,h⟩
    exact ⟨idx j,h⟩

def terminalPay (g : Game Answer) :=
  let z := {c with otherBad := false}
  (if signal g c ∨ s.suffixHit d z then (1 : ℝ≥0∞) else 0) + s.suffixFee d z

theorem terminal_eq (g : Game Answer)
    (silent : ∀ i : Fin q, i.val < 4 →
      ¬(s.tick d {c with otherBad := false} i).mark (d i)) :
    readout g (s.restReward d) c = s.terminalPay d c g := by
  unfold readout terminalPay
  dsimp only
  rw [s.fee_suffix, s.hit_suffix d _ silent]

/-- The tape remains the original independent fair draw after swapping
the outer averages. The two terminal lookup tables are fixed first. -/
theorem rest_tables (g : Game Answer) (dd : ProbComp (Option Answer))
    (silent : ∀ (e : Tape q) (z : CoreState) (i : Fin q), i.val < 4 →
        ¬(s.tick e z i).mark (e i)) :
    s.rest g dd =
    expectedValue (tab (fun _ : ShrincsGolf.Message => (config g).r0Dist)) fun r =>
      expectedValue (tab (fun _ : Salt × ShrincsGolf.Message => dd)) fun H =>
        avg (fair q) fun e =>
          s.terminalPay e (erun (config g) r H (s.player e) q (2^40) emptyCore).1 g := by
  have swap {A B : Type} (p : ProbComp A) (u : ProbComp B) (f : Tape q → A → B → ℝ≥0∞) :
      avg (fair q) (fun e => expectedValue p fun r => expectedValue u (f e r)) =
      expectedValue p (fun r => expectedValue u fun H => avg (fair q) fun e => f e r H) := by
    rw [avg_ev (fair q) p (fun e r => expectedValue u (f e r))]
    exact congrArg (expectedValue p) (funext fun r => avg_ev (fair q) u (fun e => f e r))
  unfold rest tables
  have read (e : Tape q) (z : CoreState) :
      readout g (s.restReward e) z = s.terminalPay e z g := s.terminal_eq e z g (silent e _)
  simp only [read]
  exact swap _ _ (fun e r H =>
    s.terminalPay e (erun (config g) r H (s.player e) q (2^40) emptyCore).1 g)

end ServiceTag
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
