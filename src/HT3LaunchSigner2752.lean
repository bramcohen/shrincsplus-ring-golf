import HT3Launch2752
import SignEntry2752

/-! Recover a fixed-hash path from the interpreter at a cut and
supply the loaded signer prefix through the first parent seek. -/
namespace ShrincsGolf.Riscv.FixedSegment
open OracleComp OracleSpec RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base (execute_pure_ordinary_none)
set_option autoImplicit false

variable {image : Image} {h : Hash} {post : MachineState → Prop} {s : MachineState}

/-- A finite interpreter prefix can be used with the local path rules.
Only an unfinished execution needs to satisfy the continuation. -/
theorem of_prefix (fuel : Nat)
    (next : let e := evalWithAnswerFn h (execute image fuel s)
            e.exit = .unfinished → post e.state) :
    let e := evalWithAnswerFn h (execute image fuel s)
    FixedSegment image h post s e.compressions e.residual := by
  induction fuel generalizing s with
  | zero => exact .next (next rfl)
  | succ n ih =>
    cases hf : fetch image s with
    | none =>
      simp [execute, hf, Execution.residual]
      exact .closed (.miss hf)
    | some i =>
      rcases Classical.em (i = .base .ECALL) with e | e
      · subst i
        cases hv : (s.getReg .x5 = 0 && hashArgumentsValid s) with
        | false =>
          have path : FixedSegment image h post s 0 1 := .closed (.stop hf hv)
          simp only [execute, hf, hv, Bool.false_eq_true, if_false]
          split <;> simpa [Execution.residual] using path
        | true =>
          obtain ⟨h0, valid⟩ := Bool.and_eq_true _ _ |>.mp hv
          rw [execute_hash n hf (of_decide_eq_true h0) valid,
            evalWithAnswerFn_bind, evalWithAnswerFn_map] at next ⊢
          simp only [Execution.charge, Execution.residual, Nat.mul_add, Nat.add_sub_add_left]
          exact .hash hf (of_decide_eq_true h0) valid (ih next)
      · cases hs : ordinaryStep s i with
        | none =>
          simp [execute_pure_ordinary_none n hf e hs, Execution.residual]
          exact .closed (.fault hf e hs)
        | some t =>
          rw [execute_ordinary n hf hs, evalWithAnswerFn_map] at next ⊢
          have paid := execute_hashCharged image h n t
          unfold HashCharged at paid
          simp only [Execution.charge, Execution.residual, Nat.zero_add,
            Nat.add_sub_assoc paid]
          exact .steps (.step hf hs (.refl t)) (ih next)

#print axioms of_prefix
end ShrincsGolf.Riscv.FixedSegment

namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open LeafMark (Mode Runs)
open PaidSign (Piece)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {m : Mode} {h : Hash} {s t : MachineState} {i j b : Nat}
  {sk : SecretKey} {msg : Message} {P : MachineState → Prop}

theorem segment (run : Runs m h s t i j b) (ok : P t) :
    FixedSegment m.image h P s b (j - ORACLE_QUERY_RISCV_CYCLES * b) := by
  have eq : evalWithAnswerFn h (Riscv.execute m.image i s) =
      ⟨.unfinished,t,j,b⟩ := by
    have a := run 0
    rw [Nat.zero_add, evaluated_execute_zero] at a
    simpa [Execution.charge] using a
  have path := FixedSegment.of_prefix (image := m.image) (s := s) (h := h)
    (post := P) i (by rw [eq]; exact fun _ => ok)
  rw [eq] at path
  exact path

def First (sk : SecretKey) (h : Hash) :=
  Loaded .sign h (sk.extractLsb' 128 128) 0x1010 0x18d0

theorem invocation (inv : Signer.Entry.Invocation sk msg
    (initialState legacy2752 .sign (sk,msg)) s) (h : Hash) :
    ∃ t i j, Runs .sign h s t i j 380724 ∧ i ≤ 31226465 ∧ j ≤ 89047877 ∧
      First sk h t := by
  have reads : (readBuffer (initialState legacy2752 .sign (sk,msg)) 0 32,
      readBuffer (initialState legacy2752 .sign (sk,msg)) 48 32) = (sk,msg) :=
    (Signer.Entry.initial sk msg).inputs
  have key : readBuffer s 0 32 = sk := by
    rw [← (Prod.mk.inj reads).1]
    simp only [readBuffer, MachineState.getByte, MachineState.getMem, inv.mem]
  obtain ⟨t,i,j,r,a,b,done⟩ := signer inv.pc inv.index key h
  rw [inv.ret,inv.base] at done
  exact ⟨t,i,j,r,a,b,done⟩

theorem loaded_signer (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState legacy2752 .sign (sk,msg)
    ∃ t i j, Runs .sign h s t i j 380724 ∧ i ≤ 31226469 ∧ j ≤ 89047881 ∧
      First sk h t := by
  obtain ⟨start,inv⟩ := Signer.Entry.start sk msg
  obtain ⟨t,i,j,r,a,b,done⟩ := invocation inv h
  refine ⟨t,4+i,4+j,LeafAll.join (LeafAll.steps (m:=.sign) start) r,
    by omega,by omega,done⟩

theorem tree (inv : Signer.Entry.Invocation sk msg
    (initialState legacy2752 .sign (sk,msg)) s)
    (rest : ∀ t, First sk h t → Piece Signer.image h P t b) :
    Piece Signer.image h P s (380724 + b) := by
  obtain ⟨t,i,j,r,_,_,done⟩ := invocation inv h
  have path : Piece Signer.image h (First sk h) s 380724 := ⟨_,segment r done⟩
  exact path.bind rest

#print axioms segment
#print axioms loaded_signer
#print axioms tree
end Alias29.U2752.HT3.Launch
