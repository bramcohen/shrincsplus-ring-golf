import Uniform2752JoinBack

/-! A request sent to the indicated child either abandons the entire
stack at full or returns with both of the prefixes needed by this row.
The same rule applies at the root. -/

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

def Deeper (a : Layer) (q : Hash) (T : Tree) (f : Tree.Prepare) (j : Nat) :=
  ∀ k, j < k → k < count a → Request a q T f k

theorem ask (saved : AllSaved plan a q s T f) (cov : Covered s a)
    (mode : ModeZero a s) (lo : 1 ≤ j) (high : 2*j+1 < count a)
    (children : Deeper a q T f j) (off : cursorAt s j = 0)
    (path : Steps Signer.image s cycles cycles t) (keep : TopSeek.Kept s t)
    (here : AtSeek t a (requestIndex j (stepAt s j))) :
    ∃ p u n, Travel a q T f (j+1) plan p s u n ∧
      (AtFull u a ∨ (delivered u a j = delivered s a j ∧ stepAt u j = stepAt s j ∧
        cursorAt u j = 0 ∧ Seen u a j (stepAt u j+1) ∧ u.pc = loc (seekPC a) 18 ∧
        u.getReg .x4 = w (base (requestIndex j (stepAt u j))))) := by
  let k := requestIndex j (stepAt s j)
  have lt : j < k := by unfold k requestIndex;omega
  have hi : k < count a := by unfold k requestIndex;omega
  have move : Travel a q T f k plan plan s t 0 := Travel.quiet saved cov path keep
  obtain ⟨p,u,n,run,reply⟩ := children k lt hi move.saved move.covered (move.mode mode) here
  have both := move.trans run
  refine ⟨p,u,_,both.lower lt,?_⟩
  rcases reply with full | ⟨back,reg,fresh⟩
  · exact .inl full
  obtain ⟨len,step,cur⟩ := both.before hi lt
  have seen := cov j lo high
  rw [drawsAt,off,if_pos rfl,Nat.add_zero] at seen
  have same : delivered t a k = delivered s a k := by
    rw [delivered,delivered,TopBatch.read_congr keep.mem]
  rw [same] at fresh
  refine .inr ⟨len,step,cur.trans off,?_,back,by rw [step];exact reg⟩
  rw [step]
  exact seen.returned fresh (both.grows _ (by omega) (by omega)) (both.grows _ (by omega) high)

#print axioms ask
end
end Alias29.U2752.JoinSweep
