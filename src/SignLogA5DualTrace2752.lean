import SignLogA5FirstCut2752

/-! Recover one ordered call list on both cuts. See SignLogA5FirstReturn2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Clear
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Scan.CapBootRange (either)
open Scan.TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 20000

theorem dualTrace {h : Hash} {s t : MachineState} {n : ℕ}
    (path : Prefix image h firstCut s t n) :
    Prefix image h either s t n ∧ Prefix image h returnedPC s t n ∧
    ∃ qs, TracePrefix h either s t n qs ∧ TracePrefix h returnedPC s t n qs := by
  induction n generalizing s with
  | zero =>
    obtain rfl := path.zero
    exact ⟨.refl,.refl,[],.refl,.refl⟩
  | succ n ih =>
    obtain ⟨go,i,op,cs⟩ := path.split
    have a : ¬ either s := fun e => go (.inl e)
    have b : ¬ returnedPC s := fun e => go (.inr e)
    rcases cs with ⟨rfl,mode,valid⟩ | ⟨u,step⟩
    · have one := Prefix.hash (im := image) (h := h) go op mode valid
      obtain ⟨left,right,qs,l,r⟩ := ih (one.cancel path)
      rw [show n+1 = 1+n by omega]
      exact ⟨(Prefix.hash a op mode valid).trans left,(Prefix.hash b op mode valid).trans right,
        [hashInput s] ++ qs,(TracePrefix.hash a op mode valid).trans l,
        (TracePrefix.hash b op mode valid).trans r⟩
    · have one := Prefix.ordinary (im := image) (h := h) go op step
      obtain ⟨left,right,qs,l,r⟩ := ih (one.cancel path)
      rw [show n+1 = 1+n by omega]
      exact ⟨(Prefix.ordinary a op step).trans left,(Prefix.ordinary b op step).trans right,
        qs,(TracePrefix.ordinary a op step).trans l,(TracePrefix.ordinary b op step).trans r⟩

#print axioms dualTrace
end Alias29.U2752.SignerLog.HT3Clear
