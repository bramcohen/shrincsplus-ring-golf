import SignImageStages2752

/-! The output-only stage program. See docs/reduction/SignTargetStages2752.md. -/
namespace Alias29.U2752.Signer.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.KeygenPath (selfRunUntil queryTrace)
open Uniform2752.SignRows (AddressStages Stages TreeResult Within)
open Uniform2752.Digest (Place)
open Uniform2754.Calls.Digest (Stage)
open Attached (Layer afterReveal missPC)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

def install (s : MachineState) (target cursor : ℕ) (pc : Word) : MachineState :=
  let t := s.writeWords 0x18f0 [BitVec.ofNat 64 target, 0]
  (t.writeWords 0x1908 [HT3.dst cursor]).setPC pc

def start (v : MachineState) (p : Place) (target : ℕ) (l : Layer) : MachineState :=
  let s := ImageStages.decode (ImageStages.pay v 0 (BitVec.ofNat 256 p.1.val) p)
  match l with
  | .ht2 => s
  | .ht1 => install s target (Attached.Route.cursor p .ht1) (afterReveal .ht2)
  | .ht0 => install s target (Attached.Route.cursor p .ht0) (afterReveal .ht1)

def successPC (l : Layer) : Word := Lower.exitPC (Attached.lower l)

def stop (l : Layer) (s : MachineState) : Prop :=
  s.pc = successPC l ∨ s.pc = missPC l ∨ s.pc = 0x136c

def run (v : MachineState) (l : Layer) (target : ℕ) (p : Place) :=
  selfRunUntil image (stop l) CYCLE_LIMIT (start v p target l)

def readTarget (s : MachineState) : ℕ := (s.getMem 0x18f0).toNat

theorem path_target {l : Lower.Layer} {r k : ℕ} {pairs : Lower.Pairs} {s t : MachineState}
    (out : Lower.Output l r k pairs s t) :
    readTarget t = Lower.label l r pairs s % Lower.divisor l := by
  unfold readTarget
  rw [out.target]
  have small : Lower.label l r pairs s % Lower.divisor l < 2^64 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by cases l <;> decide)) (by cases l <;> decide)
  rw [HT3.word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

def fromLeaf {L : Type} (f : L → OracleComp HashSpec (MachineState × ExecCost))
    (base : L) (l : Layer) : OracleComp HashSpec (TreeResult L ℕ) :=
  Uniform2752.SignRows.Record.run (f base) (fun _ => 0) >>= fun r =>
    pure (decide (r.1.1.pc = successPC l), fun i =>
      (r.1.2.blocks, readTarget (evalWithAnswerFn r.2 (f i)).1))

theorem leaf_eval {L : Type} (f : L → OracleComp HashSpec (MachineState × ExecCost))
    (base i : L) (l : Layer) (h : Hash)
    (covered : Within {q | q ∈ queryTrace h (f base)} h (f i)) :
    evalWithAnswerFn h (AddressStages.selectLeaf (fromLeaf f base l) i) =
      ((evalWithAnswerFn h (f base)).2.blocks,
       decide ((evalWithAnswerFn h (f base)).1.pc = successPC l),
       readTarget (evalWithAnswerFn h (f i)).1) := by
  simp only [AddressStages.select_eval, fromLeaf, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    Uniform2752.SignRows.Record.value,
    Uniform2752.SignRows.Record.replay h (f base) (fun _ => 0) (f i) covered]

def ownerStart (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place)
    (target : ℕ) : MachineState :=
  install (ImageStages.decode (ImageStages.pay v sa a p)) target
    (Attached.Route.cursor p .ht0 + Attached.Route.depth p .ht0) (afterReveal .ht0)

def owner (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place) (target : ℕ) :
    OracleComp HashSpec (ℕ × Option Unit) :=
  selfRunUntil image (fun s => s.pc = 0x1450 ∨ s.pc = 0x136c) CYCLE_LIMIT
    (ownerStart v sa a p target) >>= fun r =>
    pure (r.2.blocks, if ImageStages.issued r.1 then some () else none)

def program (v : MachineState) : AddressStages ℕ Unit where
  ht2 d := fromLeaf (fun c => run v .ht2 0 (0,0,c,d)) 0 .ht2
  ht1 cd t := fromLeaf (fun b => run v .ht1 t (0,b,cd)) 0 .ht1
  ht0 bcd t := fromLeaf (fun a => run v .ht0 t (a,bcd)) 0 .ht0
  owner := owner v

def S (v : MachineState) (sa : Salt) (a : BitVec 256) : Stages ℕ Unit := (program v).S sa a

def visit (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place) :
    OracleComp HashSpec (Stage ⊕ Unit) := (S v sa a).compose p

end
end Alias29.U2752.Signer.Scan.TargetStages
