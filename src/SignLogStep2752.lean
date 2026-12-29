import SignGatePaid
import SignLogSkip2752
import SignLogLoop2752

/-!
Main's `Live.step` (`SignGatePaid`) on `SignerLog.image`.

* `segment'`: main's `Ready.segment` on `im`, from `SignLogRoute2752.call` and `.route`.
* `reject'`: the shared three-instruction reject at `0x136c` on `im`.
* `Live'`, `after'`: the capped `Live` (`SignLogCapLive2752`: 15 slots, absolute index below
  `bound (15 - k)`) and main's `after` with the log invariant `LogInv st.1 s` added.
* `Marked'`: main's `Marked` with `Piece im`, `Live'`, `after'` and the redesign's loop
  `bridgePhys` (`SignLogLoop2752`). This is the paid-branch hypothesis.
* `step'`: main's `Live.step` on `im` for `bridgePhys`. A live scan state pays the digest block. On
  `pick = none` it skips to the next live state, with `LogInv` kept since the log words are
  `Outside`, or rejects once the next index reaches the cap. On `pick = some` it jumps to `0x1378` and continues by
  `Marked'`. The capped `Live.more` and `Live.stop` name no image.

Of the paid path, only `Marked'` is left as a hypothesis.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Digest (Mark Place pick)
open Alias29.U2752.Signer.Scan (Frame reply Invariant halt TargetReady)
open Alias29.U2752.SignerLog.Cap (Ready advance Live bound)
open Alias29.U2752.SignerLog.History (im)
open Alias29.U2752.SignerLog.Keys (LogInv)
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t : MachineState} {h : Hash} {mark : Mark} {inv : Invariant}
  {n k : Nat} {st : St} {i : Nat}

/-- **`Ready.segment` on the redesign image.** -/
theorem segment' (r : Ready entry h i s) (target : TargetReady s mark) :
    let a := h (SaltWire.index entry h i)
    FixedSegment im h (fun t => t.pc = DigestGate.nextPC 0x1358 mark a ∧ Frame s t ∧
      ∀ p, t.getMem p = (reply s a).getMem p) s 1 (101 + DigestGate.ticks a) := by
  intro a
  obtain ⟨t, tail, pc, f, mem⟩ := Alias29.U2752.Signer.Scan.Log.route r target a
  rw [show 101 + DigestGate.ticks a = 12 + ((89 + DigestGate.ticks a) + 0) by omega]
  refine ((Alias29.U2752.Signer.Scan.Log.call r).fixed h).bind (b' := 0) ?_
  rintro u rfl
  exact .steps tail (.next ⟨pc, f, mem⟩)

private theorem reject_steps (pc : s.pc = 0x136c) :
    Steps im s 2 2 (halt s) ∧ fetch im (halt s) = some (.base .ECALL) := by
  let u := execInstrBr s (.ADDI .x5 .x0 1)
  have first : fetch im s = some (.base (.ADDI .x5 .x0 1)) :=
    (CodeAt.fetch_at exit_at' 3 _ rfl s pc).trans rfl
  have up : u.pc = 0x1370 := congrArg (· + 4) pc
  have second : fetch im u = some (.base (.ADDI .x10 .x0 1)) :=
    (CodeAt.fetch_at exit_at' 4 _ rfl u up).trans rfl
  have endpc : (halt s).pc = 0x1374 := congrArg (· + 4) up
  exact ⟨.step first rfl (.step second rfl (.refl _)),
    (CodeAt.fetch_at exit_at' 5 _ rfl _ endpc).trans rfl⟩

/-- The shared reject on the redesign image. -/
theorem reject' (pc : s.pc = 0x136c) :
    FixedSegment im h (fun _ => False) s 0 3 := by
  obtain ⟨run, last⟩ := reject_steps pc
  exact .steps run (.closed (.stop last rfl))

/-- The shared reject returns failure in exactly three cycles and issues no HASH. -/
theorem failure' (pc : s.pc = 0x136c) (h : Hash) (fuel : Nat) :
    evalWithAnswerFn h (Riscv.execute im (fuel+3) s) =
      ⟨.failure, halt s, 3, 0⟩ := by
  obtain ⟨run, last⟩ := reject_steps pc
  rw [show fuel+3 = fuel+1+2 from rfl, run.execute, evalWithAnswerFn_map,
    execute_halt fuel last rfl]
  rfl

/-- `Live` with the log invariant of the failed history. -/
def Live' (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (n k : Nat) (st : St) (s : MachineState) : Prop :=
  Live entry h mark inv n k st s ∧ LogInv st.1 s

def after' (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (n k : Nat) (d : Decision St) (t : MachineState) : Prop :=
  match d with
  | .issue => False
  | .skip x => Live' entry h mark inv n (k+1) x t
  | .retry x => Live' entry h mark inv n k x t

variable {Out : Type} {m : Message} {T : Tariff}
  {visit : SaltWire.Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}

/-- Main's `Marked` on the redesign image. -/
def Marked' (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (p : PaidLoop St (BitVec 256)) : Prop :=
  ∀ n k st s, Live' entry h mark inv (n+1) (k+1) st s →
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    ∀ place, pick mark a = some place → 1 ≤ p.charge n k st a ∧
    ∀ t : MachineState, t.pc = 0x1378 →
    Frame s t → (∀ p, t.getMem p = (reply s a).getMem p) →
    Piece im h (after' entry h mark inv n k (p.visit n k st a)) t (p.charge n k st a - 1)

/-- **`Live.step` on the redesign image.** -/
theorem step' (l' : Live' entry h mark inv (n+1) (k+1) st s) (loaded : Loop.Loaded entry m)
    (fee : T.skip = 1)
    (rest : Marked' entry h mark inv (Phys.bridgePhys T mark visit m entry (SaltWire.hide entry h))) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    let p := Phys.bridgePhys T mark visit m entry (SaltWire.hide entry h)
    Piece im h (after' entry h mark inv n k (p.visit n k st a)) s (p.charge n k st a) := by
  intro a p
  have l := l'.1
  let i := 2^25 - (n+1)
  have upper := l.fuel.2
  have live : i < 2^25 := by unfold i; omega
  have start : Piece im h (fun t => t.pc = DigestGate.nextPC 0x1358 mark a ∧
      Frame s t ∧ ∀ b, t.getMem b = (reply s a).getMem b) s 1 := ⟨_, segment' l.ready l.target⟩
  cases picked : pick mark a with
  | none =>
    have miss : Phys.selectPhys mark st.1 a = none := by
      unfold Phys.selectPhys; rw [picked]; rfl
    obtain ⟨cost, decision⟩ := Phys.bridgePhys_skip loaded T mark visit (SaltWire.hide entry h)
      (n := n) (by omega) k st a miss
    rw [decision, cost, fee]
    refine start.bind (c := 0) ?_
    rintro t ⟨pc,f,mem⟩
    have logt : LogInv st.1 (advance t i) :=
      Alias29.U2752.SignerLog.Keys.LogInv.frame l'.2 (fun j hj => by
        change t.getMem _ = _
        rw [mem]
        exact (Alias29.U2752.Signer.Scan.reply_frame s a).mem _ (log_outside j hj))
    have atInc : t.pc = 0x1364 := by rw [pc, DigestGate.nextPC, picked]; rfl
    have run := skip' l.ready live atInc f
    by_cases more : 2^25 - n < bound (15 - (k+1))
    · exact ⟨_, .steps run (.next ⟨l.more more f, logt⟩)⟩
    · have atEnd : (advance t i).pc = 0x136c := l.stop more f
      have done := reject' (h := h) atEnd
      refine ⟨5, .steps (o := 3) run ?_⟩
      exact done.bind (b' := 0) (o' := 0) (fun _ no => no.elim)
  | some place =>
    obtain ⟨take, follow⟩ := rest n k st s l' place picked
    change 1 ≤ p.charge n k st a at take
    rw [show p.charge n k st a = 1 + (p.charge n k st a - 1) by omega]
    refine start.bind ?_
    rintro t ⟨pc,f,mem⟩
    have atJump : t.pc = 0x1360 := by rw [pc, DigestGate.nextPC, picked]; rfl
    obtain ⟨o',suffix⟩ := follow (t.setPC 0x1378) rfl (f.setPC _) mem
    exact ⟨_, .steps (jump' atJump) suffix⟩

#print axioms segment'
#print axioms reject'
#print axioms failure'
#print axioms step'

end Alias29.U2752.SignerLog.Scan
