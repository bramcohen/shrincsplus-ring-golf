import HT3LaunchRetained2752
import HT3LaunchSigner2752

/-! Supply the first parent, the actual run that reaches it and the
retained signer marks to a continuation on that same state. -/

namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open LeafMark (Runs)
open PaidSign (Piece)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {h : Hash} {s : MachineState} {b : Nat}
  {sk : SecretKey} {msg : Message} {P : MachineState → Prop}

theorem invocation_retained (inv : Signer.Entry.Invocation sk msg
    (initialState legacy2752 .sign (sk,msg)) s) (h : Hash) :
    ∃ t i j, Runs .sign h s t i j 380724 ∧ i ≤ 31226465 ∧ j ≤ 89047877 ∧
      First sk h t ∧ Retained.Range h s t 0 389340 i := by
  have reads : (readBuffer (initialState legacy2752 .sign (sk,msg)) 0 32,
      readBuffer (initialState legacy2752 .sign (sk,msg)) 48 32) = (sk,msg) :=
    (Signer.Entry.initial sk msg).inputs
  have key : readBuffer s 0 32 = sk := by
    rw [← (Prod.mk.inj reads).1]
    simp only [readBuffer, MachineState.getByte, MachineState.getMem, inv.mem]
  obtain ⟨t,i,j,r,hi,hj,done,marks,_⟩ := signer_retained inv.pc inv.index key h
  rw [inv.ret,inv.base] at done
  exact ⟨t,i,j,r,hi,hj,done,marks⟩

/-- The loader's four ordinary instructions are included in both the
execution bound and the prefix to each individual mark visit. -/
theorem loaded_signer_retained (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState legacy2752 .sign (sk,msg)
    ∃ t i j, Runs .sign h s t i j 380724 ∧ i ≤ 31226469 ∧ j ≤ 89047881 ∧
      First sk h t ∧ Retained.Range h s t 0 389340 i := by
  obtain ⟨start,inv⟩ := Signer.Entry.start sk msg
  obtain ⟨t,i,j,r,hi,hj,done,marks⟩ := invocation_retained inv h
  have entry := Retained.skip (Retained.ordinary (h := h) start) (Nat.zero_le _)
    (fun p _ => congrFun inv.mem p)
  exact ⟨t,4+i,4+j,LeafAll.join (LeafAll.steps (m := .sign) start) r,
    by omega,by omega,done,entry.trans marks⟩

/-- Bind the paid prefix at precisely the witnessed endpoint. The
continuation sees the caller's invocation and the same lengths used by
the interpreter run and by every retained mark witness. -/
theorem tree_retained (inv : Signer.Entry.Invocation sk msg
    (initialState legacy2752 .sign (sk,msg)) s)
    (rest : ∀ t i j, Signer.Entry.Invocation sk msg (initialState legacy2752 .sign (sk,msg)) s →
      Runs .sign h s t i j 380724 → i ≤ 31226465 → j ≤ 89047877 →
      First sk h t → Retained.Range h s t 0 389340 i → Piece Signer.image h P t b) :
    Piece Signer.image h P s (380724 + b) := by
  obtain ⟨t,i,j,r,hi,hj,done,marks⟩ := invocation_retained inv h
  have path : Piece Signer.image h (fun u => u = t) s 380724 :=
    ⟨_,segment (P := fun u => u = t) r rfl⟩
  apply path.bind
  rintro u rfl
  exact rest _ i j inv r hi hj done marks

#print axioms invocation_retained
#print axioms loaded_signer_retained
#print axioms tree_retained
end Alias29.U2752.HT3.Launch
