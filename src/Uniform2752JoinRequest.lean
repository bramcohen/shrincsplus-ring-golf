import Uniform2752JoinQuiet

/-! Requests to a nonroot producer. An exhausted row retries the same
producer with a larger STEP. Reaching the capacity of any producer
on the call path transfers control directly to full. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinClean (scan pack)
open Uniform2752.JoinReuse (Pair)
open Uniform2752.JoinPackets (header)
open Uniform2752.Trees (Shape)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall
open JoinNode (Node Match)
open JoinAction (slots)
open TopBatch.Next (Layout)
open TopBatch (w read)
open JoinBand (Band)
open Signer.Scan.RingRows (Run)
open TopSeek (loc)
open LowerFrames (seekPC count_le count base capacity modulus)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

def AtSeek (s : MachineState) (a : Layer) (j : Nat) :=
  s.pc = seekPC a ∧ s.getReg .x4 = w (base j)

def AtFull (s : MachineState) (a : Layer) :=
  s.pc = loc (seekPC a) (LowerSeek.fullIndex (seekPC a))

def Reply (a : Layer) (j : Nat) (s t : MachineState) :=
  AtFull t a ∨ (t.pc = loc (seekPC a) 18 ∧ t.getReg .x4 = w (base j) ∧
    delivered t a j = delivered s a j+1)

def Retry (a : Layer) (j : Nat) (s t : MachineState) :=
  AtSeek t a j ∧ delivered t a j = delivered s a j ∧ stepAt t j = stepAt s j+1

def Once (a : Layer) (q : Hash) (T : Tree) (f : Tree.Prepare)
    (j : Nat) (p : Plan) (s : MachineState) :=
  ∃ r t n, Travel a q T f j p r s t n ∧ (Reply a j s t ∨ Retry a j s t)

def Request (a : Layer) (q : Hash) (T : Tree) (f : Tree.Prepare) (j : Nat) :=
  ∀ {p s}, AllSaved p a q s T f → Covered s a → ModeZero a s → AtSeek s a j →
    ∃ r t n, Travel a q T f j p r s t n ∧ Reply a j s t

variable {a : Layer} {q : Hash} {T : Tree} {f : Tree.Prepare} {p r v : Plan}
  {s t u : MachineState} {i j n m added : Nat}

theorem Once.prepend (h : Travel a q T f i p r s t n)
    (len : delivered t a i = delivered s a i) (step : stepAt t i = stepAt s i)
    (next : Once a q T f i r t) : Once a q T f i p s := by
  obtain ⟨v,u,m,run,out⟩ := next
  refine ⟨v,u,_,h.trans run,?_⟩
  rw [Reply,Retry,len,step] at out
  exact out

theorem request_of_once
    (one : ∀ {p s}, AllSaved p a q s T f → Covered s a → ModeZero a s → AtSeek s a i →
      Once a q T f i p s) : Request a q T f i := by
  intro p s saved cov init pc
  have bound : stepAt s i < 2^32 := (s.getWord32 (w (base i+24))).isLt
  generalize eq : 2^32-stepAt s i = fuel
  induction fuel generalizing p s with
  | zero => omega
  | succ k ih =>
    obtain ⟨r,t,n,path,stop | ⟨back,len,step⟩⟩ := one saved cov init pc
    · exact ⟨r,t,n,path,stop⟩
    have lim : stepAt t i < 2^32 := (t.getWord32 (w (base i+24))).isLt
    obtain ⟨v,u,m,rest,done⟩ := ih path.saved path.covered (path.mode init) back lim (by omega)
    rw [Reply,len] at done
    exact ⟨v,u,_,path.trans rest,done⟩

theorem request_tree
    (one : ∀ i, 2 ≤ i → i < count a →
      (∀ j, i < j → j < count a → Request a q T f j) →
      ∀ {p s}, AllSaved p a q s T f → Covered s a → ModeZero a s → AtSeek s a i →
        Once a q T f i p s)
    (lo : 2 ≤ i) (hi : i < count a) : Request a q T f i := by
  generalize eq : count a-i = depth
  induction depth using Nat.strong_induction_on generalizing i with
  | h depth ih =>
    apply request_of_once
    apply one i lo hi
    intro j lt bound
    exact ih (count a-j) (by omega) (by omega) bound rfl

#print axioms request_of_once
#print axioms request_tree
end
end Alias29.U2752.JoinSweep
