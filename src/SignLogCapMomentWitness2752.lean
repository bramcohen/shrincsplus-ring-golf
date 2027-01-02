import SignLogCapMomentTraceData2752
import SignLogA5FirstReturn2752

/-! The keyed top state and mark for CERT.3.2.K2.
See docs/reduction/KeyedTopWitness2752.md. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest RiscvZkvm.Rv64
open Uniform2752.Digest (Mark)
open Uniform2752.Asked (calls eval_on_calls)
open Classical

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
noncomputable section

variable {D : Finset Query}

def topTree (sk : SecretKey) : OracleComp HashSpec
    (Option (Alias29.Images.FieldTree.Node × Alias29.Images.FieldTree.Node)) :=
  Top.root Top.scanFull sk

def hashOfView (kv : D → Option (BitVec 256)) : Hash :=
  extend D ∅ (fun q => (kv q).getD 0)

def treeF (sk : SecretKey) (m : Message) (kv : D → Option (BitVec 256)) : MachineState :=
  (evalWithAnswerFn (hashOfView kv) (BootProof.topCall sk m)).1

def markF (sk : SecretKey) (_ : Message) (kv : D → Option (BitVec 256)) : Mark :=
  match evalWithAnswerFn (hashOfView kv) (topTree sk) with
  | some p => Signer.TopTokens.mark p
  | none => fun _ => 0

def treeK (sk : SecretKey) : Sample D → MachineState :=
  keyedView (treeF sk) (topTree sk)

def markK (sk : SecretKey) : Sample D → Mark :=
  keyedView (markF sk) (topTree sk)

theorem hashOfView_agree {α : Type} (top : OracleComp HashSpec α) (x : Sample D) :
    ∀ q ∈ keyRead top x, hashOfView (keyView top x) q = hashOf x q := by
  intro q hq
  by_cases hD : q ∈ D
  · rw [hashOf_mem (x := x) ⟨q, hD⟩]
    simp [hashOfView, extend, hD, keyView, hq]
  · rw [hashOf_out hD]
    simp [hashOfView, extend, hD] <;> rfl

theorem eval_keyView {α β : Type} (top : OracleComp HashSpec α)
    (run : OracleComp HashSpec β) (x : Sample D)
    (within : ∀ q ∈ calls (hashOf x) run, q ∈ keyRead top x) :
    evalWithAnswerFn (hashOfView (keyView top x)) run = evalWithAnswerFn (hashOf x) run :=
  eval_on_calls _ _ run fun q hq => hashOfView_agree top x q (within q hq)

theorem calls_keyView {α : Type} (top : OracleComp HashSpec α) (x : Sample D) :
    calls (hashOfView (keyView top x)) top = calls (hashOf x) top :=
  calls_on_calls _ _ top (hashOfView_agree top x)

theorem markK_eq (sk : SecretKey) (x : Sample D) :
    markK sk x = match evalWithAnswerFn (hashOf x) (topTree sk) with
      | some p => Signer.TopTokens.mark p
      | none => fun _ => 0 := by
  unfold markK keyedView markF
  rw [eval_keyView (topTree sk) (topTree sk) x (fun _ hq => hq)]

theorem treeK_eq (sk : SecretKey) (x : Sample D)
    (within : ∀ q ∈ calls (hashOf x) (BootProof.topCall sk x.1),
      q ∈ keyRead (topTree sk) x) :
    treeK sk x = (evalWithAnswerFn (hashOf x) (BootProof.topCall sk x.1)).1 := by
  unfold treeK keyedView treeF
  rw [eval_keyView (topTree sk) (BootProof.topCall sk x.1) x within]

#print axioms hashOfView_agree
#print axioms eval_keyView
#print axioms calls_keyView
#print axioms markK_eq
#print axioms treeK_eq

end
end Alias29.U2752.LogCap.Price
