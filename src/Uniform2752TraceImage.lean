import SignVisitRun
import Uniform2752Loop
import Uniform2752AskedReads
import Uniform2752TracePrefix

/-! Built in isolation before landing. Image-independent half of the trace bridge: for ANY image whose visit
blocks satisfy `BodiesT`, the machine trace of the whole counter run is the concatenation of the
per-visit queries, in order, and for the seeded loop this equals `Asked.calls h (loop ..)`.

Nothing here mentions a particular image. `TraceDet` is NOT used: the block hypothesis fixes the
trace of every block (`issued`), so determinism of the machine is not needed. -/

namespace Alias29.U2752.SignLoop.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Issued OracleComp
open Alias29.SignRetry Alias29.SignRetry.Machine
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

variable {im : Image} {h : Hash} {S : Type}

/-! ### 1. Trace-carrying path to the final HALT -/

/-- A trace-carrying nonfaulting path from `s` to the issuing HALT (`fail = false`) or the
rejecting HALT (`fail = true`). -/
def TEnd (im : Image) (h : Hash) (fail : Bool) (s : MachineState) (tr : List Query) : Prop :=
  ∃ b o, TPrefix im h (if fail then HaltOne im else Halt im) s tr b o

/-- Sequencing: the second segment has a fixed trace `tr₂` from every state the first reaches. -/
theorem TPrefix.bind {post post₂ : MachineState → Prop} {s : MachineState}
    {tr tr₂ : List Query} {b o : Nat} (run : TPrefix im h post s tr b o)
    (tail : ∀ t, post t → ∃ b₂ o₂, TPrefix im h post₂ t tr₂ b₂ o₂) :
    ∃ B O, TPrefix im h post₂ s (tr ++ tr₂) B O := by
  induction run with
  | next ok =>
    obtain ⟨b₂, o₂, t⟩ := tail _ ok
    exact ⟨b₂, o₂, by simpa using t⟩
  | steps run _ ih => obtain ⟨B, O, t⟩ := ih; exact ⟨B, _, .steps run t⟩
  | hash op _ ih => obtain ⟨B, O, t⟩ := ih; exact ⟨_, _, .hash op t⟩
  | weaken _ _ _ ih => exact ih

theorem TEnd.of_prefix {post : MachineState → Prop} {fail : Bool} {s : MachineState}
    {tr tr₂ : List Query} {b o : Nat} (run : TPrefix im h post s tr b o)
    (tail : ∀ t, post t → TEnd im h fail t tr₂) : TEnd im h fail s (tr ++ tr₂) :=
  run.bind tail

theorem TEnd.issue {s : MachineState} (ok : Halt im s) : TEnd im h false s [] :=
  ⟨0, 0, .next ok⟩

theorem TEnd.reject {s : MachineState} (bad : HaltOne im s) : TEnd im h true s [] :=
  ⟨0, 0, .next bad⟩

/-- A TEnd forgets to the existing `Ends.path`. -/
theorem TEnd.path {fail : Bool} {s : MachineState} {tr : List Query} (e : TEnd im h fail s tr) :
    Path h im False (if fail then HaltOne im else Halt im) s := by
  obtain ⟨_, _, r⟩ := e
  exact r.toPrefix.path

/-! ### 2. The counter tail is silent (mirror of `Tail.finish`) -/

variable {s u : MachineState} {n k slots fuel : Nat} {retry : Bool}

theorem Tail.trace {ready : MachineState → Prop} {fail : Bool} {tr : List Query}
    (tail : Tail im slots n k retry ready s u) (fits : slots < 2^64)
    (count : regs.left slots (n+1) (k+1) s)
    (last : empty retry n k → fail = true)
    (cont : ¬empty retry n k → ∀ v, ready v →
      regs.left slots n (if retry then k else k+1) v → TEnd im h fail v tr)
    (done_nil : empty retry n k → tr = []) :
    TEnd im h fail u tr := by
  obtain ⟨same, back, dest, tmp, code, next⟩ := tail
  obtain ⟨v, run, done⟩ := code.run (s := u) rfl fits (same.left count)
  by_cases stop : empty retry n k
  · rw [if_pos stop] at done
    rw [last stop, done_nil stop]
    exact ⟨0, _, .steps run (.next done)⟩
  · rw [if_neg stop] at done
    obtain ⟨b, o, t⟩ := cont stop v (next v stop done) done.left
    exact ⟨b, _, .steps run t⟩

/-! ### 3. Block hypothesis and the induction -/

variable {step : Visit S Unit} {ready : S → MachineState → Prop} {p : Plan}

/-- HYPOTHESIS (per image). `issued n k x` is the list of hash queries that the visit with
counters `(n,k)` and abstract state `x` issues, as a function of the abstract state only. For each
block: from a ready state with live counters the machine reaches the boundary of the decision with
exactly these queries, within the priced budgets. This is `Bodies` with a trace added. -/
def BodiesT (im : Image) (h : Hash) (p : Plan) (fuel slots : Nat) (step : Visit S Unit)
    (ready : S → MachineState → Prop) (issued : Nat → Nat → S → List Query) : Prop :=
  ∀ n < fuel, ∀ k < slots, ∀ x s, ready x s → regs.left slots (n+1) (k+1) s →
    let d := step n k x ()
    ∃ b o, fitsPrefix p b o d ∧
      TPrefix im h (boundary im slots n k ready s d) s (issued n k x) b o

theorem BodiesT.toBodies {issued : Nat → Nat → S → List Query}
    (body : BodiesT im h p fuel slots step ready issued) : Bodies im h p fuel slots step ready := by
  intro n hn k hk x s ok count
  obtain ⟨b, o, pay, run⟩ := body n hn k hk x s ok count
  exact ⟨b, o, pay, run.toPrefix⟩

/-- The queries along the abstract run, in the recursion of `exhausted`. -/
def trace (step : Visit S Unit) (issued : Nat → Nat → S → List Query) :
    Nat → Nat → S → List Query
  | n+1, k+1, x => issued n k x ++
      (match step n k x () with
        | .issue => []
        | .skip y => trace step issued n (k+1) y
        | .retry y => trace step issued n k y)
  | _, _, _ => []

/-- The machine trace of the whole counter run is the abstract trace. -/
theorem BodiesT.trace_end {issued : Nat → Nat → S → List Query}
    (body : BodiesT im h p fuel slots step ready issued) (fits : slots < 2^64)
    (n k : Nat) (hn : n ≤ fuel) (hk : k ≤ slots) (more : 0 < n) (room : 0 < k)
    (x : S) (s : MachineState) (ok : ready x s) (count : regs.left slots n k s) :
    TEnd im h (exhausted step n k x (fun _ => ())) s (trace step issued n k x) := by
  induction n generalizing k x s with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨b, o, pay, run⟩ := body n hn k hk x s ok count
      rw [exhausted, trace]
      cases d : step n k x () with
      | issue =>
        rw [d] at run
        exact TEnd.of_prefix (tr₂ := []) run fun _ halt => TEnd.issue halt
      | skip y =>
        rw [d] at run
        refine TEnd.of_prefix run ?_
        intro u atTail
        refine atTail.trace fits count ?_ ?_ ?_
        · intro last
          have z : n = 0 := by simpa [empty] using last
          subst n
          rfl
        · intro live v hv left
          simp [empty] at live
          exact ih _ (by omega) hk (by omega) room y v hv left
        · intro e
          have z : n = 0 := by simpa [empty] using e
          subst n
          rfl
      | retry y =>
        rw [d] at run
        refine TEnd.of_prefix run ?_
        intro u atTail
        refine atTail.trace fits count ?_ ?_ ?_
        · rintro (z | ⟨_, z⟩)
          · subst n; rfl
          · subst k; cases n <;> rfl
        · intro live v hv left
          simp [empty] at live
          exact ih _ (by omega) (by omega) (by omega) (by omega) y v hv left
        · rintro (z | ⟨_, z⟩)
          · subst n; rfl
          · subst k; cases n <;> rfl

/-! ### 4. The oracle loop asks the abstract trace -/

end Alias29.U2752.SignLoop.Counter

namespace Uniform2752.Loop
open ShrincsGolf OracleComp Alias29.Contest Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Alias29.Contest.SaltWire (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
noncomputable section
set_option autoImplicit false

variable {Pl Out : Type} (J : Job Pl Out) (m : Message) (base : Salt) (top slots : ℕ)

/-- The queries of one attempt: the message query, then the visit if a place is selected.
This is the `issued` function the block hypothesis must match. -/
def issuedOf (h : Hash) (n : ℕ) (fs : History Pl) : List Query :=
  msg (nonce base top n) m ::
    (match J.select fs (h (msg (nonce base top n) m)) with
      | none => []
      | some s => Asked.calls h (J.visit (nonce base top n) (h (msg (nonce base top n) m)) s))

private theorem calls_hQuery (h : Hash) (q : Query) : Asked.calls h (hQuery q) = [q] := rfl

private theorem eval_hQuery' (h : Hash) (q : Query) : evalWithAnswerFn h (hQuery q) = h q := rfl

/-- `Asked.calls` of the seeded loop is the abstract trace of `exhausted`'s recursion
(`k = slots - j` slots left). -/
theorem calls_loop (h : Hash) :
    ∀ (n j : ℕ) (fs : History Pl), j ≤ slots →
      Asked.calls h (loop J m base top slots n j fs) =
        Alias29.U2752.SignLoop.Counter.trace (visitAt J m base top h)
          (fun n _ fs => issuedOf J m base top h n fs) n (slots - j) fs := by
  intro n
  induction n with
  | zero => intro j fs _; simp [loop, Alias29.U2752.SignLoop.Counter.trace]
  | succ n ih =>
    intro j fs hj
    by_cases hlt : j < slots
    · obtain ⟨k, hk⟩ : ∃ k, slots - j = k + 1 := ⟨slots - j - 1, by omega⟩
      rw [hk]
      rcases hs : J.select fs (h (msg (nonce base top n) m)) with _ | s
      · have ih' := ih j fs hj
        rw [hk] at ih'
        simp only [loop, if_pos hlt, Asked.calls_bind, calls_hQuery, eval_hQuery',
          Alias29.U2752.SignLoop.Counter.trace, issuedOf, visitAt, Uniform2752.Loop.step, hs,
          ih', List.singleton_append, List.cons_append, List.nil_append]
      · rcases hv : evalWithAnswerFn h
            (J.visit (nonce base top n) (h (msg (nonce base top n) m)) s) with stage | b
        · have ih' := ih (j + 1) (⟨s, stage⟩ :: fs) (by omega)
          have e : slots - (j + 1) = k := by omega
          rw [e] at ih'
          simp only [loop, if_pos hlt, Asked.calls_bind, calls_hQuery, eval_hQuery',
            Alias29.U2752.SignLoop.Counter.trace, issuedOf, visitAt, Uniform2752.Loop.step, hs, hv,
            ih', List.singleton_append, List.cons_append, List.nil_append, List.append_assoc]
        · simp [loop, if_pos hlt, Asked.calls_bind, calls_hQuery, eval_hQuery',
            Alias29.U2752.SignLoop.Counter.trace, issuedOf, visitAt, Uniform2752.Loop.step, hs, hv]
    · have e : slots - j = 0 := by omega
      rw [e]
      simp [loop, hlt, Alias29.U2752.SignLoop.Counter.trace]
end
end Uniform2752.Loop

namespace Alias29.U2752.SignLoop.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Issued OracleComp
open Alias29.SignRetry
set_option autoImplicit false

/-- Final bridge for an ARBITRARY image. If every visit block of `im` issues the queries
`issuedOf ..` (hypothesis `BodiesT`), then from a ready state with full counters the machine
reaches the closing HALT with trace exactly `Asked.calls h (loop J m base top slots top 0 fs)`;
hence, with `Sublist` for free, every query that `Asked.calls h (J.visit ..)` lists for a
selected visit occurs in the machine trace. -/
theorem trace_end_calls {Pl Out : Type} {im : Image} {h : Hash} {p : Plan} {fuel slots : Nat}
    {J : Uniform2752.Loop.Job Pl Out} {m : Message}
    {base : Alias29.Contest.SaltWire.Salt}
    {ready : Uniform2752.Loop.History Pl → MachineState → Prop}
    (body : BodiesT im h p fuel slots (Uniform2752.Loop.visitAt J m base fuel h) ready
      (fun n _ fs => Uniform2752.Loop.issuedOf J m base fuel h n fs))
    (fits : slots < 2^64) (more : 0 < fuel) (room : 0 < slots)
    {fs : Uniform2752.Loop.History Pl} {s : MachineState} (ok : ready fs s)
    (count : regs.left slots fuel slots s) :
    ∃ tr, TEnd im h (exhausted (Uniform2752.Loop.visitAt J m base fuel h) fuel slots fs
        (fun _ => ())) s tr ∧
      tr = Uniform2752.Asked.calls h (Uniform2752.Loop.loop J m base fuel slots fuel 0 fs) := by
  refine ⟨_, body.trace_end fits fuel slots le_rfl le_rfl more room fs s ok count, ?_⟩
  rw [Uniform2752.Loop.calls_loop J m base fuel slots h fuel 0 fs (Nat.zero_le _), Nat.sub_zero]

/-- Sublist form for `RunReach.outside_fail` / `outside_full`: the visit's calls of attempt `n`
are a sublist of the issued list, which is a segment of the machine trace. -/
theorem visit_calls_sublist_issued {Pl Out : Type} (J : Uniform2752.Loop.Job Pl Out) (m : Message)
    (base : Alias29.Contest.SaltWire.Salt)
    (top : Nat) (h : Hash) (n : Nat) (fs : Uniform2752.Loop.History Pl) (p : Pl)
    (sel : J.select fs (h (Short2755.Primary.RootGame.Alias29.External.Projection.msg
      (Uniform2752.Loop.nonce base top n) m)) = some p) :
    (Uniform2752.Asked.calls h (J.visit (Uniform2752.Loop.nonce base top n)
      (h (Short2755.Primary.RootGame.Alias29.External.Projection.msg
        (Uniform2752.Loop.nonce base top n) m)) p)).Sublist
      (Uniform2752.Loop.issuedOf J m base top h n fs) := by
  unfold Uniform2752.Loop.issuedOf
  rw [sel]
  exact List.sublist_cons_of_sublist _ (List.Sublist.refl _)

#print axioms trace_end_calls
#print axioms visit_calls_sublist_issued
end Alias29.U2752.SignLoop.Counter
