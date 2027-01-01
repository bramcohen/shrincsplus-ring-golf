import SignLogCapIssue2752
import SignLogCapInstalled2752
import Top2752KeygenTie
import SignTopTokens

/-! Recover the generated key on a hit and reject the no-pair branch.
See SignLogCapIssue2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.LogCap
open SignerLog.History (im)
open KeygenPath (selfRunUntil)
open Signer.TopTokens (mark)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def atScan (z : MachineState) (h : Hash) :=
  (evalWithAnswerFn h (selfRunUntil im (fun u => u.pc = 0x1238) CYCLE_LIMIT z)).1

def packetKey (h : Hash) (p : Node × Node) :=
  evalWithAnswerFn h (KeygenTie.plan.root (KeygenTie.narrow p))

def AtPair (z : MachineState) (h : Hash) (m : Message) (p : Node × Node) : Prop :=
  ∃ tree, Ready z tree h (mark p) 0 0 (atScan z h) ∧
    Visits z h m (packetKey h p) (fun t a => t = tree ∧ a = mark p)

def TopMiss (z : MachineState) (h : Hash) : Prop :=
   ∃ t, Arrived z h t ∧ t.pc = 0x1010 ∧ t.getReg .x10 = 0

theorem pair_key {b : Keygen.Budget} {sk : SecretKey} {h : Hash}
    {p : Node × Node} {pk : PublicKey}
    (run : Keygen.Local sub b KeygenTie.plan sk) (fits : b.bound < CYCLE_LIMIT)
    (key : (evalWithAnswerFn h (sub.run .keygen sk)).output = some pk)
    (pair : evalWithAnswerFn h (Top.root Top.scanFull sk) = some p) :
    pk = packetKey h p := by
  have e := (run.run fits h).1
  rw [key,KeygenTie.model,evalWithAnswerFn_map,pair] at e
  exact Option.some.inj e

theorem issue_key {b : Keygen.Budget}
    (run : ∀ sk, Keygen.Local sub b KeygenTie.plan sk) (fits : b.bound < CYCLE_LIMIT)
    (noneFound : ∀ sk m h, evalWithAnswerFn h (Top.root Top.scanFull sk) = none →
      TopMiss (initialState sub .sign (sk,m)) h)
    (found : ∀ sk m h p, evalWithAnswerFn h (Top.root Top.scanFull sk) = some p →
      AtPair (initialState sub .sign (sk,m)) h m p) : Statement := by
  apply issue_of_visits installed
  intro h sk m pk key
  cases pair : evalWithAnswerFn h (Top.root Top.scanFull sk) with
  | none =>
    refine ⟨fun _ _ => False,.inl (noneFound sk m h pair),?_⟩
    intro n hn k hk tree a fs s bad
    exact False.elim bad
  | some p =>
    obtain ⟨tree,start,visit⟩ := found sk m h p pair
    rw [pair_key (run sk) fits key pair]
    exact ⟨fun t a => t = tree ∧ a = mark p,.inr ⟨tree,mark p,⟨rfl,rfl⟩,start⟩,visit⟩

#print axioms pair_key
#print axioms issue_key
end
end Alias29.U2752.SignerLog.CapIssue
