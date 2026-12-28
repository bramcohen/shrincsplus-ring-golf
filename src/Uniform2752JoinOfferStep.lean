import Uniform2752JoinRootWrite
import Uniform2752JoinIssued

/-! The root owns no output array. Its logical prefix counts offers,
and each offered pair points to slots already delivered by its children. -/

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
open JoinLoop (fieldNat)
open Signer.Scan.RingRows (Run)
open TopSeek (loc field)
open LowerFrames (seekPC count_le count base capacity modulus)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

variable {plan : Plan} {a : Layer} {q : Hash} {s t : MachineState}
  {T : Tree} {f : Tree.Prepare} {j cycles : Nat}

variable {out : List Pair}

structure RootData (p : Plan) (a : Layer) (s : MachineState) : Prop where
  kids : read s (base 1+16) = base 2
  left : p.label 2 = modulus a 1
  right : p.label 3 = modulus a 1

def Offers (p : Plan) (a : Layer) (s : MachineState) (xs : List Pair) :=
  JoinPick.RootCursor (p.child 2) (p.child 3) (modulus a 1) (stepAt s 1) (cursorAt s 1) xs

def RootHave (p : Plan) (a : Layer) (s : MachineState) (xs : List Pair) :=
  JoinPick.Have (seekPC a) s (JoinPick.test (p.child 2) (p.child 3) (modulus a 1))
    (p.child 2).first.length (p.child 3).first.length (xs.length+1) xs

def OfferStep (a : Layer) (q : Hash) (T : Tree) (f : Tree.Prepare)
    (p : Plan) (s : MachineState) (xs : List Pair) :=
  ∃ r t n, Travel a q T f 1 p r s t n ∧
    ((AtFull t a ∧ RootData r a t ∧ cursorAt t 1 = 0 ∧ Offers r a t xs) ∨ (RootData r a t ∧
      ((AtSeek t a 1 ∧ stepAt t 1 = stepAt s 1+1 ∧ Offers r a t xs) ∨
       (t.pc = loc (seekPC a) (LowerSeek.matchedIndex (seekPC a)) ∧
        t.getReg .x4 = w (base 1) ∧ Issued t a 2 (t.getReg .x17) ∧
        Issued t a 3 (t.getReg .x18) ∧ ∃ p, Offers r a t (xs ++ [p])))))

theorem OfferStep.prepend {r : Plan} {n : Nat} (run : Travel a q T f 1 plan r s t n)
    (eq : stepAt t 1 = stepAt s 1) (next : OfferStep a q T f r t out) :
    OfferStep a q T f plan s out := by
  obtain ⟨v,u,m,h,post⟩ := next
  rw [eq] at post
  exact ⟨v,u,_,run.trans h,post⟩

theorem RootData.issued (z : RootData plan a s) (saved : AllSaved plan a q s T f)
    (cov : Covered s a) {p : Pair} (st : Offers plan a s (out ++ [p]))
    (pair : JoinRecover.PairAt (plan.child 2) (plan.child 3)
      (JoinPick.body (plan.child 2) (plan.child 3) p) (s.getReg .x17) (s.getReg .x18)) :
    Issued s a 2 (s.getReg .x17) ∧ Issued s a 3 (s.getReg .x18) := by
  have hi : 3 < count a := by cases a <;> decide
  have left := (saved 2 (by decide) (by omega)).state.expose
  have right := (saved 3 (by decide) hi).state.expose
  rw [z.left] at left
  rw [z.right] at right
  have time := Uniform2752.JoinState.Frame.emitted (z := p) st (by simp)
  exact issued_pair (j := 1) left right hi (cov 1 le_rfl hi) time pair

#print axioms OfferStep.prepend
#print axioms RootData.issued
end
end Alias29.U2752.JoinSweep
