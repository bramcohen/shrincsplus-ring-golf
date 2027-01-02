import SignLogCapMomentPaidCut2752
import SignLogCapMomentSkipClock2752
import SignLogBothStops2752

/-! Exact firstness from a classified physical query list. See FirstPaidCut2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open KeygenPath (selfRunUntil)
open Uniform2752.Asked (calls)
set_option autoImplicit false

/-- All the instructions of a witnessed prefix may be replayed without its stop guard. -/
theorem unstop_trace {h : Hash} {stop : MachineState → Prop}
    {s t : MachineState} {n : ℕ} {qs : List Query}
    (pre : Prefix image h stop s t n) (trace : TracePrefix h stop s t n qs) :
    Prefix image h (fun _ => False) s t n ∧ TracePrefix h (fun _ => False) s t n qs := by
  let run := selfRunUntil image stop n s
  let endState := evalWithAnswerFn h run
  have observed := pre 0
  change (endState.1, endState.2.steps) = (t, n) at observed
  have exactCalls := trace 0
  change calls h run = qs ++ [] at exactCalls
  rw [List.append_nil] at exactCalls
  have path := less_stops h (early := stop) (later := fun _ => False) (fun _ f => f.elim) n s
  change Prefix image h (fun _ => False) s endState.1 endState.2.steps ∧
    TracePrefix h (fun _ => False) s endState.1 endState.2.steps (calls h run) at path
  rwa [congrArg Prod.fst observed, congrArg Prod.snd observed, exactCalls] at path

#print axioms unstop_trace
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Uniform2752.Digest (Mark)
open SignerLog (image sub)
open Signer.Scan (atHash)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
open Classical

variable {D : Finset Query} (sk : SecretKey) {α : Type} (top : OracleComp HashSpec α) (m : Message)
  (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
  (mark0 : Message → (D → Option (BitVec 256)) → Mark) (g : D → BitVec 256)

theorem callsG_append_scan {r k j : ℕ}
    (openAt : runOpen sub sk ((m, g) : Sample D) r)
    (ready : rdy sk top m tree0 mark0 g k j (runState sub sk ((m, g) : Sample D) r)) :
    callsG sk m g (r + 13) = callsG sk m g r ++ [scanQuery sub sk k ((m, g) : Sample D)] := by
  let x : Sample D := (m, g)
  let h := hashOf x
  let z := entryOf sub sk x
  let s := runState sub sk x r
  obtain ⟨_, scan⟩ := ready
  have call := LogCap.call scan
  have safe : SignerLog.HT3Clear.SafeFetch image (fun _ => False) h z r :=
    fun _ _ _ op => ⟨not_false, op⟩
  obtain ⟨pre, trace⟩ := SignerLog.HT3Clear.transported safe openAt
  have prep := ordinary_prefix (h := h) call.prep
  have hashStep : Prefix image h (fun _ => False) (atHash s)
      (writeHash (atHash s) (h (hashInput (atHash s)))) 1 :=
    .hash not_false call.atHash.op call.atHash.mode call.atHash.valid
  have hashTrace : TracePrefix h (fun _ => False) (atHash s)
      (writeHash (atHash s) (h (hashInput (atHash s)))) 1 [hashInput (atHash s)] :=
    .hash not_false call.atHash.op call.atHash.mode call.atHash.valid
  have qeq : hashInput (atHash s) = scanQuery sub sk k x := call.atHash.input
  rw [qeq] at hashStep hashTrace
  have run := fixed_of_trace_prefix ((pre.trans prep.1).trans hashStep)
    ((trace.trans prep.2).trans hashTrace)
  simpa only [Nat.add_assoc, List.append_nil] using run.2.2

theorem no_ready_in_classified_suffix {k n r T j : ℕ} {qs : List Query}
    (after : n ≤ r) (room : r+13 ≤ T)
    (callsAt : callsG sk m g T = callsG sk m g n ++ qs)
    (tags : ∀ q ∈ qs, q = SaltWire.seed (zM sk m) ∨ unpackWord q.2 0 ≠ 3 ∨
      q = scanQuery sub sk k ((m, g) : Sample D))
    (openAt : runOpen sub sk ((m, g) : Sample D) r)
    (ready : rdy sk top m tree0 mark0 g (k+1) j (runState sub sk ((m, g) : Sample D) r)) :
    False := by
  let x : Sample D := (m, g)
  let h := hashOf x
  let z := entryOf sub sk x
  let q := scanQuery sub sk (k+1) x
  obtain ⟨before, e₁⟩ := calls_execute_mono h (sub.image .sign) z after
  obtain ⟨afterward, e₂⟩ := calls_execute_mono h (sub.image .sign) z room
  change callsG sk m g n ++ before = callsG sk m g r at e₁
  change callsG sk m g (r+13) ++ afterward = callsG sk m g T at e₂
  have one : callsG sk m g (r+13) = callsG sk m g r ++ [q] :=
    callsG_append_scan sk top m tree0 mark0 g openAt ready
  have same : callsG sk m g n ++ qs = callsG sk m g n ++ (before ++ ([q] ++ afterward)) := by
    calc
      _ = callsG sk m g T := callsAt.symm
      _ = callsG sk m g (r+13) ++ afterward := e₂.symm
      _ = _ := by rw [one, ← e₁]; simp only [List.append_assoc]
  have seen : q ∈ qs := by rw [List.append_cancel_left same]; simp
  obtain ⟨_, scan⟩ := ready
  have live := scan.live.2
  have small : k+1 < 2^25 := by omega
  have forbidden : ¬ Before (zM sk m) (seedG sk m g) (k+1) q := by
    change ¬ Before (zM sk m) (seedG sk m g) (k+1) (scanQuery sub sk (k+1) x)
    rw [scanQuery_eq_stream]
    exact scan_not_before' _ _ small
  apply forbidden
  rcases tags q seen with seed | other | current
  · exact .inr (.inl seed)
  · exact .inr (.inr other)
  · exact .inl ⟨k, Nat.lt_succ_self k, current.trans (scanQuery_eq_stream sk m g k)⟩

theorem next_cut_eq_of_classified_ready {k n u j j' : ℕ} {qs : List Query}
    (cut : cutsG sk top m tree0 mark0 g k = some (n, j))
    (after : n < u) (room : u < CYCLE_LIMIT) (count : j' = j ∨ j' = j+1)
    (openAt : runOpen sub sk ((m, g) : Sample D) u)
    (ready : rdy sk top m tree0 mark0 g (k+1) j' (runState sub sk ((m, g) : Sample D) u))
    (callsAt : callsG sk m g u = callsG sk m g n ++ qs)
    (tags : ∀ q ∈ qs, q = SaltWire.seed (zM sk m) ∨ unpackWord q.2 0 ≠ 3 ∨
      q = scanQuery sub sk k ((m, g) : Sample D)) :
    cutsG sk top m tree0 mark0 g (k+1) = some (u, j') := by
  have quiet := (ready_clock sk (keyedView tree0 top) (keyedView mark0 top) openAt ready).1
  have callsPadded := (callsG_eq_of_runBlocks_eq sk m g (u := u+12)
    (Nat.le_add_right u 12) quiet).trans callsAt
  have candidate : rdy sk top m tree0 mark0 g (k+1) j (runState sub sk ((m, g) : Sample D) u) ∨
      rdy sk top m tree0 mark0 g (k+1) (j+1) (runState sub sk ((m, g) : Sample D) u) := by
    rcases count with eq | eq
    · exact .inl (by simpa only [eq] using ready)
    · exact .inr (by simpa only [eq] using ready)
  obtain ⟨level, found⟩ := Cuts.next_at cut after room openAt candidate (by
    intro r nr ru _ openR hready
    rcases hready with left | right
    · exact no_ready_in_classified_suffix sk top m tree0 mark0 g nr.le
        (by omega) callsPadded tags openR left
    · exact no_ready_in_classified_suffix sk top m tree0 mark0 g nr.le
        (by omega) callsPadded tags openR right)
  obtain ⟨_, actual⟩ := (Cuts.cutAt_spec found).2.2
  obtain ⟨_, supplied⟩ := ready
  have levels : level = j' := actual.paid.symm.trans supplied.paid
  rwa [levels] at found

theorem no_next_cut_of_classified_plateau {k n u j : ℕ} {qs : List Query}
    (cut : cutsG sk top m tree0 mark0 g k = some (n, j))
    (callsAt : callsG sk m g u = callsG sk m g n ++ qs)
    (stable : ∀ T, u ≤ T → runBlocks sub sk ((m, g) : Sample D) T =
      runBlocks sub sk ((m, g) : Sample D) u)
    (tags : ∀ q ∈ qs, q = SaltWire.seed (zM sk m) ∨ unpackWord q.2 0 ≠ 3 ∨
      q = scanQuery sub sk k ((m, g) : Sample D)) :
    cutsG sk top m tree0 mark0 g (k+1) = none := by
  cases e : cutsG sk top m tree0 mark0 g (k+1) with
  | none => rfl
  | some p =>
    obtain ⟨r,j'⟩ := p
    have after := Cuts.cutAt_succ cut e
    obtain ⟨_,openAt,ready⟩ := Cuts.cutAt_spec e
    let T := max u (r+13)
    have callsPadded := (callsG_eq_of_runBlocks_eq sk m g (Nat.le_max_left u (r+13))
      (stable T (Nat.le_max_left u (r+13)))).trans callsAt
    exact (no_ready_in_classified_suffix sk top m tree0 mark0 g after.le
      (Nat.le_max_right u (r+13)) callsPadded tags openAt ready).elim

#print axioms callsG_append_scan
#print axioms no_ready_in_classified_suffix
#print axioms next_cut_eq_of_classified_ready
#print axioms no_next_cut_of_classified_plateau
end
end Alias29.U2752.LogCap.Price
