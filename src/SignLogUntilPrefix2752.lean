import Uniform2752KeygenLaunch

/-! Prefixes of the stopped interpreter. See SignLogOfferLoop2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
open Alias29.U2752.KeygenPath (selfRunUntil hashCost stepCost)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
noncomputable section

def observe (im : Image) (h : Hash) (stop : MachineState → Prop) (k : ℕ) (s : MachineState) :=
  let r := evalWithAnswerFn h (selfRunUntil im stop k s)
  (r.1, r.2.steps)

def Prefix (im : Image) (h : Hash) (stop : MachineState → Prop)
    (s t : MachineState) (n : ℕ) : Prop :=
  ∀ k, observe im h stop (k+n) s =
    ((observe im h stop k t).1, n + (observe im h stop k t).2)

variable {im : Image} {h : Hash} {stop : MachineState → Prop}
    {s t u : MachineState} {n m k : ℕ}

theorem Prefix.refl : Prefix im h stop s s 0 := by
  intro k
  simp

theorem Prefix.trans (a : Prefix im h stop s t n) (b : Prefix im h stop t u m) :
    Prefix im h stop s u (n+m) := by
  intro k
  rw [show k + (n+m) = k + m + n by omega, a (k+m), b k, Nat.add_assoc]

theorem Prefix.ordinary {i : Instruction} (go : ¬ stop s)
    (op : fetch im s = some i) (step : ordinaryStep s i = some t) :
    Prefix im h stop s t 1 := by
  intro k
  unfold observe
  conv_lhs => rw [selfRunUntil, if_neg go, op]
  split
  · contradiction
  next eq => exact absurd (Option.some.inj eq) (ordinaryStep_ne_ecall step)
  next j _ eq =>
    have e : i = j := Option.some.inj eq
    subst j
    simp only [step, evalWithAnswerFn_map]
    rfl

theorem Prefix.hash (go : ¬ stop s) (op : fetch im s = some (.base .ECALL))
    (mode : s.getReg .x5 = 0) (valid : hashArgumentsValid s = true) :
    Prefix im h stop s (writeHash s (h (hashInput s))) 1 := by
  intro k
  unfold observe
  conv_lhs => rw [selfRunUntil, if_neg go, op]
  simp only [mode, valid, decide_true, Bool.and_self, if_true, evalWithAnswerFn_bind,
    evalWithAnswerFn_hQuery, evalWithAnswerFn_map]
  rfl

#print axioms Prefix.refl
#print axioms Prefix.trans
#print axioms Prefix.ordinary
#print axioms Prefix.hash
def Endpoint (im : Image) (stop : MachineState → Prop) (s : MachineState) : Prop :=
  stop s ∨ (fetch im s = some (.base .ECALL) ∧ s.getReg .x5 = 1)

theorem Endpoint.observe_eq (done : Endpoint im stop s) :
    observe im h stop k s = (s,0) := by
  cases k with
  | zero => rfl
  | succ n =>
    unfold observe
    rw [selfRunUntil]
    split
    · rfl
    next no =>
      obtain ⟨op,mode⟩ := Or.resolve_left done no
      rw [op]
      simp only [mode, show decide ((1 : Word) = 0) = false by decide,
        Bool.false_and, Bool.false_eq_true, if_false]
      rfl

theorem Prefix.finish (path : Prefix im h stop s t n)
    (done : Endpoint im stop t) (room : n ≤ k) :
    observe im h stop k s = (t,n) := by
  rw [← Nat.sub_add_cancel room, path (k-n), done.observe_eq]
  rfl

#print axioms Endpoint.observe_eq
#print axioms Prefix.finish
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue
