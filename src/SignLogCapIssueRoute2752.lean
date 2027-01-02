import SignLogCapScan2752
import SignLogCapSkip2752
import SignLogPaid2752
import IssuedPaths
import EvaluatedExecuteZero
import ExecutionChargeAlgebra

/-! See docs/reduction/SignLogCapIssueLoop2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.Images
open Alias29.U2752.LogCap
open Alias29.U2752.Signer.Scan (TFixed atHash reply Paying)
open Alias29.Contest.SaltWire.Machine.Example (scanCode)
open Alias29.U2752.SignerLog.History (im)
open Uniform2752.Digest (Place Mark)
open Uniform2752.GiveUp.Phys (selectPhys)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry tree s : MachineState} {i j : ℕ} {fs : Uniform2752.Loop.History Place}
    {h : Hash} {mark : Mark}

private def scanEntryCode : List (BitVec 32) := 0x000c8913 :: scanCode

private theorem scanEntry_at : CodeAt im 0x1238 scanEntryCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private def fallsThrough : Micro → Bool
  | .alu .. | .store .. => true
  | _ => false

private theorem scanEntry_flow : ∀ k : Fin 12,
    ((decodeInstruction (scanEntryCode[k.val]'(Nat.lt_succ_of_lt k.isLt))).bind
      classify).any fallsThrough = true := by decide +kernel

private theorem scanEntry_next {s t : MachineState} {k : Nat} {op : Instruction}
    (hk : k < 12) (pc : s.pc = 0x1238 + BitVec.ofNat 64 (4*k))
    (fetches : fetch im s = some op) (step : ordinaryStep s op = some t) :
    t.pc = 0x1238 + BitVec.ofNat 64 (4*(k+1)) := by
  have code : k < scanEntryCode.length := by exact Nat.lt_succ_of_lt hk
  rw [CodeAt.fetch_at scanEntry_at k _ (List.getElem?_eq_getElem code) s pc] at fetches
  have flow := scanEntry_flow ⟨k,hk⟩
  change ((decodeInstruction scanEntryCode[k]).bind classify).any fallsThrough = true at flow
  rw [fetches] at flow
  cases cls : classify op with
  | none => simp [cls] at flow
  | some instr =>
    have keep : fallsThrough instr = true := by simpa [cls] using flow
    rw [classify_sound cls] at step
    have next : t.pc = s.pc + 4 := by
      cases instr <;> simp [fallsThrough] at keep
      case alu => cases step; rfl
      case store =>
        simp only [Micro.exec] at step
        split at step
        · cases step; rfl
        · cases step
    rw [next, pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    rfl

/-- Ordinary execution from the scan entry stops at or before the scan HASH.
See `docs/reduction/SignLogSkipCut2752.md`. -/
theorem scanEntry_ordinary {t : MachineState} {n c : Nat}
    (run : Steps im s n c t) (pc : s.pc = 0x1238) :
    n ≤ 12 ∧ t.pc = 0x1238 + BitVec.ofNat 64 (4*n) := by
  have advance (k : Nat) (hk : k ≤ 12)
      (start : s.pc = 0x1238 + BitVec.ofNat 64 (4*k)) :
      k+n ≤ 12 ∧ t.pc = 0x1238 + BitVec.ofNat 64 (4*(k+n)) := by
    clear pc
    induction run generalizing k with
    | refl => exact ⟨hk,start⟩
    | @step s u t op n c fetches step rest ih =>
      have hlt : k < 12 := by
        by_cases h : k < 12
        · exact h
        · have eq : k = 12 := by omega
          subst k
          have ecall := CodeAt.fetch_at scanEntry_at 12 0x00000073 rfl s start
          rw [ecall] at fetches
          have same : Instruction.base .ECALL = op := Option.some.inj fetches
          exact (ordinaryStep_ne_ecall step same.symm).elim
      have next := scanEntry_next hlt start fetches step
      obtain ⟨bound,last⟩ := ih (k+1) (by omega) next
      rw [show k+(n+1) = k+1+n by omega]
      exact ⟨bound,last⟩
  simpa using advance 0 (by decide) pc

private theorem scanEntry_later_pc {k : Nat} (hk : 0 < k) (bound : k ≤ 12) :
    (0x1238 : Word) + BitVec.ofNat 64 (4*k) ≠ 0x1238 ∧
    (0x1238 : Word) + BitVec.ofNat 64 (4*k) ≠ 0x136c := by
  have check : ∀ k : Fin 13, 0 < k.val →
      (0x1238 : Word) + BitVec.ofNat 64 (4*k.val) ≠ 0x1238 ∧
      (0x1238 : Word) + BitVec.ofNat 64 (4*k.val) ≠ 0x136c := by decide +kernel
  exact check ⟨k,by omega⟩ hk

private theorem split_steps {t : MachineState} {n c k : Nat}
    (run : Steps im s n c t) (hk : k ≤ n) :
    ∃ u a b, Steps im s k a u ∧ Steps im u (n-k) b t := by
  induction run generalizing k with
  | refl =>
    have eq : k = 0 := by omega
    subst k
    exact ⟨_,0,0,.refl _, .refl _⟩
  | @step s u t op n c hf hs rest ih =>
    cases k with
    | zero => exact ⟨s,0,_,.refl _, .step hf hs rest⟩
    | succ k =>
      obtain ⟨v,a,b,front,back⟩ := ih (k := k) (by omega)
      exact ⟨v,_,b,.step hf hs front,by simpa using back⟩

private theorem steps_at_end {t : MachineState} {n c : Nat} (run : Steps im s n c t) (h : Hash) :
    evalWithAnswerFn h (Riscv.execute im n s) =
      ({ exit := .unfinished, state := t, cycles := 0, compressions := 0 } : Execution).charge c 0 := by
  have exactRun := run.execute 0
  rw [Nat.zero_add] at exactRun
  rw [exactRun, evalWithAnswerFn_map, evaluated_execute_zero]

/-- A proper ordinary prefix of a route to the next cut cannot already be at scan entry. -/
theorem before_scan_cut {t : MachineState} {k n c : Nat}
    (run : Steps im s n c t) (endpc : t.pc = 0x1238 ∨ t.pc = 0x136c)
    (h : Hash) (early : k < n) :
    (evalWithAnswerFn h (Riscv.execute im k s)).state.pc ≠ 0x1238 := by
  obtain ⟨v,_,_,front,back⟩ := split_steps run early.le
  rw [steps_at_end front h, Execution.charge_state]
  intro entryPC
  obtain ⟨bound,pc⟩ := scanEntry_ordinary back entryPC
  have neq := scanEntry_later_pc (k := n-k) (by omega) bound
  exact endpc.elim (fun e => neq.1 (pc.symm.trans e)) (fun e => neq.2 (pc.symm.trans e))

theorem scan_prepare_pc (d : ScanAt entry tree h mark fs i j s) {k : Nat}
    (hk : k ≤ 12) : (evalWithAnswerFn h (Riscv.execute im k s)).state.pc =
      0x1238 + BitVec.ofNat 64 (4*k) := by
  obtain ⟨_,_,_,front,_⟩ := split_steps (LogCap.call d).prep hk
  rw [steps_at_end front h, Execution.charge_state]
  exact (scanEntry_ordinary front d.pc).2

/-- Preserve the origin of a payment, including the actual post-answer route. -/
theorem dispatch (d : ScanAt entry tree h mark fs i j s) :
    let a := h (SaltWire.index entry h i)
    ∃ n c t, Steps im (reply s a) n c t ∧ c ≤ 413 ∧
      (Cut (Ready entry tree h mark) (i+1) j t ∨
        ∃ p, selectPhys mark fs a = some p ∧ Paying s t i a p) := by
  intro a
  have small : DigestGate.ticks a ≤ 2 := by unfold DigestGate.ticks; split <;> decide
  obtain ⟨u,run,pc,f,mem⟩ := route d d.target a
  have bound := (f.regs .x26 (by decide)).trans d.bound
  have ix := (f.regs .x25 (by decide)).trans d.ix
  cases pick : Uniform2752.Digest.pick mark a with
  | none =>
    have atSkip : u.pc = 0x1364 := by rw [pc,DigestGate.nextPC,pick]; rfl
    have sk := skip_steps Scan.exit_at' atSkip d.live ix bound
    exact ⟨_,_,_,run.trans sk,by omega,.inl (d.direct f)⟩
  | some p =>
    have atJump : u.pc = 0x1360 := by rw [pc,DigestGate.nextPC,pick]; rfl
    obtain ⟨_,_,v,check,_,cap,out⟩ :=
      LogCap.history d d.both.bitmap d.carry.saved.limits d.both.log pick
        (t := u.setPC 0x1378) rfl (f.setPC _) (fun x => mem x)
    have path := (run.trans (Scan.jump' atJump)).trans check
    rcases out with ⟨_,vp,adv⟩|⟨sel,pay⟩
    · have live := d.live
      have sk := restore_steps Scan.exit_at' Scan.restore_at' vp (i := i+1)
        (by unfold Active at live; omega) live.1 adv.counter
        ((adv.keep .x26 (by decide)).trans d.bound)
      exact ⟨_,_,_,path.trans sk,by omega,.inl (d.marked adv)⟩
    · exact ⟨_,_,v,path,by omega,.inr ⟨p,sel,pay⟩⟩

/-- The ordinary suffix of the scan when the physical selector skips. -/
theorem scan_skip_steps (d : ScanAt entry tree h mark fs i j s)
    (skip : Uniform2752.PhysSelect.kind mark fs (h (SaltWire.index entry h i)) = .skip) :
    ∃ n c t, Steps im (reply s (h (SaltWire.index entry h i))) n c t ∧
      c ≤ 413 ∧ Cut (Ready entry tree h mark) (i + 1) j t := by
  let a := h (SaltWire.index entry h i)
  have noPay : selectPhys mark fs a = none := by
    cases chosen : selectPhys mark fs a with
    | none => rfl
    | some p =>
      obtain ⟨pick, allowed⟩ := Uniform2752.GiveUp.Phys.selectPhys_some chosen
      change Uniform2752.PhysSelect.kind mark fs a = .skip at skip
      cases stratum : Uniform2752.PhysSelect.stratum fs p <;>
        simp [Uniform2752.PhysSelect.kind, Uniform2752.PhysSelect.kindOf, pick, allowed,
          stratum] at skip
  obtain ⟨_, c, _, tail, bound, out⟩ := dispatch d
  have cut := out.resolve_right fun ⟨p, chosen, _⟩ => by
    have selected : selectPhys mark fs a = some p := chosen
    rw [noPay] at selected
    cases selected
  exact ⟨_,c,_,tail,bound,cut⟩

/-- The evaluated skip reaches its same-level cut before any later scan entry. -/
theorem scan_skip_run (d : ScanAt entry tree h mark fs i j s)
    (skip : Uniform2752.PhysSelect.kind mark fs (h (SaltWire.index entry h i)) = .skip) :
    ∃ n c t, 0 < n ∧ Cut (Ready entry tree h mark) (i+1) j t ∧
      evalWithAnswerFn h (Riscv.execute im n s) = ⟨.unfinished,t,c,1⟩ ∧
      ∀ k, 0 < k → k < n → (evalWithAnswerFn h (Riscv.execute im k s)).state.pc ≠ 0x1238 := by
  obtain ⟨n,c,t,tail,_,cut⟩ := scan_skip_steps d skip
  have endpc : t.pc = 0x1238 ∨ t.pc = 0x136c := by
    rcases cut with ⟨_,ready⟩ | ⟨_,rejectPC⟩
    · exact .inl ready.pc
    · exact .inr rejectPC
  have call := LogCap.call d
  refine ⟨n+13,142+c,t,by omega,cut,?_,?_⟩
  · rw [show n+13 = n+1+12 by omega, call.execute h n]
    change (evalWithAnswerFn h (Riscv.execute im n (reply s (h (SaltWire.index entry h i))))).charge 142 1 = _
    rw [steps_at_end tail h]
    rfl
  · intro k pos early
    by_cases hk : k ≤ 12
    · rw [scan_prepare_pc d hk]
      exact (scanEntry_later_pc pos hk).1
    · obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le (show 13 ≤ k by omega)
      rw [show 13+p = p+1+12 by omega, call.execute h p, Execution.charge_state]
      exact before_scan_cut tail endpc h (by omega)

/-- A skipped scan reaches the same payment level using at most its scan block. -/
theorem scan_skip (d : ScanAt entry tree h mark fs i j s)
    (skip : Uniform2752.PhysSelect.kind mark fs (h (SaltWire.index entry h i)) = .skip) :
    FixedSegment im h (Cut (Ready entry tree h mark) (i + 1) j) s 1 425 := by
  obtain ⟨_, c, _, tail, bound, cut⟩ := scan_skip_steps d skip
  obtain ⟨prep, atQuery, one, _⟩ := LogCap.call d
  have scan : TFixed im h (Cut (Ready entry tree h mark) (i + 1) j) (atHash s)
      [SaltWire.index entry h i] ((SaltWire.index entry h i).blocks + 0) (c + 0) :=
    .hash atQuery (.steps tail (.next cut))
  rw [one] at scan
  exact (FixedSegment.steps prep scan.toFixed).weaken (by decide) (by omega)

theorem rejectPath {post : MachineState → Prop} (pc : s.pc = 0x136c) :
    Issued.Path h im True post s := by
  let u := execInstrBr s (.ADDI .x5 .x0 1)
  have first : fetch im s = some (.base (.ADDI .x5 .x0 1)) :=
    (CodeAt.fetch_at Scan.exit_at' 3 _ rfl s pc).trans rfl
  have up : u.pc = 0x1370 := congrArg (· + 4) pc
  have second : fetch im u = some (.base (.ADDI .x10 .x0 1)) :=
    (CodeAt.fetch_at Scan.exit_at' 4 _ rfl u up).trans rfl
  have endpc : (Signer.Scan.halt s).pc = 0x1374 := congrArg (· + 4) up
  have last : fetch im (Signer.Scan.halt s) = some (.base .ECALL) :=
    (CodeAt.fetch_at Scan.exit_at' 5 _ rfl _ endpc).trans rfl
  have run : Steps im s 2 2 (Signer.Scan.halt s) := .step first rfl (.step second rfl (.refl _))
  exact .steps run (.stop trivial last rfl (fun _ => by change (1 : Word) ≠ 0; decide))

#print axioms scan_skip
#print axioms scanEntry_ordinary
#print axioms before_scan_cut
#print axioms scan_skip_run
end Alias29.U2752.SignerLog.CapIssue
