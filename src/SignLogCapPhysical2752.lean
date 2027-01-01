import SignLogCapMachine2752
import SignLogCapOwnerMachine2752

/-! See docs/reduction/SignLogCapPhysical2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.Shortage (Ans)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.GiveUp.DirectRows (eligible)
open Uniform2752.GiveUp.Phys.LogCapPrefix (CapRowInput ReadyCap remFuel)
open LogRows (header oracleAt Reached)
open LogRows.Orders (CapLocal)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

variable {D : Finset Query} {sk : SecretKey} {m : Message} {mark : Digest.Mark}
    {p : Digest.Place} {k : Fin 4} {n : ℕ} {u : D → Ans} {tape : Fin (2^25) → Ans}
    {sa : Salt} {a : BitVec 256} {ref : Hash} {cover : Covers D}

def RowMachine (sk : SecretKey) (m : Message) (cover : Covers D) (p : Digest.Place)
    (k : Fin 4) (n : ℕ) (u : D → Ans) (tape : Fin (2^25) → Ans)
    (sa : Salt) (a : BitVec 256) (ref : Hash) : Prop :=
  let z := initialState sub .sign (sk,m)
  let lower := fun l : Layer => LowerMachine
    (header (p := p) (i := rowIndex l) (packet_mem cover _ _ _)) z n u tape sk m sa a ref
  match k.val with
  | 0 => OwnerMachine (header (p := p) (i := 0) (packet_mem cover _ _ _))
      z n u tape sk m sa a ref
  | 1 => lower .ht0
  | 2 => lower .ht1
  | _ => lower .ht2

theorem RowMachine.local_order (work : RowMachine sk m cover p k n u tape sa a ref) :
    CapLocal (header (p := p) (i := k) (packet_mem cover _ _ _)) (initialState sub .sign (sk,m)) n u tape
      (S sk m sa a) ref := by
  fin_cases k
  · exact OwnerMachine.local_order work
  · exact LowerMachine.local_order (l := .ht0) work
  · exact LowerMachine.local_order (l := .ht1) work
  · exact LowerMachine.local_order (l := .ht2) work

def PhysicalRows (sk : SecretKey) (m : Message) (mark : Digest.Mark) (cover : Covers D) : Prop :=
  let z := initialState sub .sign (sk,m)
  ∀ (i j : ℕ) (fs : Loop.History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    SignLogCapPotential.Active i j →
    ReadyCap z mark (visit sk m)
      (fun y => evalWithAnswerFn (extend D ∅ y.1) (markedLost sk mark) = false) i j fs x →
    ∀ a p, selectPhys mark fs a = some p →
    ∀ k : Fin 4, eligible fs p k → ∀ w : D → Ans,
      let u := Refresh.paint (lockedRun z (LogRows.C z D)
        (footPhys (LogRows.C z D) (LogRows.R D)) fs) x.1 w
      let n := remFuel i
      let tape := Function.update x.2 (Refresh.pos (2^25) n) a
      let sa := Loop.nonce (Loop.baseOf z (extend D ∅ u)) (2^25) n
      let ref := oracleAt (i := k) (p := p) z n u tape (fun _ => 0)
      LogRows.Reached k p (S sk m sa a) ref → RowMachine sk m cover p k n u tape sa a ref

theorem PhysicalRows.search (work : PhysicalRows sk m mark cover) :
    CapSearch sk m mark cover :=
  fun i j fs x live ready a p sel k active w reach =>
    (work i j fs x live ready a p sel k active w reach).local_order

def PhysicalRows.input (work : PhysicalRows sk m mark cover) :
    CapRowInput (initialState sub .sign (sk,m)) mark (visit sk m) (S sk m) (markedLost sk mark)
      (LogRows.C (initialState sub .sign (sk,m)) D) (LogRows.R D) :=
  cap_input sk m mark cover work.search

#print axioms RowMachine.local_order
#print axioms PhysicalRows.search
end
end Alias29.U2752.SignerLog.Scan.TargetStages
