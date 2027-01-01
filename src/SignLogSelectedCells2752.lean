import SignLogReturnReports2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer lower Inputs)
open Attached.Route (Picked row depth)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {l : Layer} {p : Place} {t u : MachineState} {a d : Lower.Pairs} {k : ℕ}

theorem SameCells.reverse (words : SameCells l p u t d)
    (model : Inputs l (Attached.Route.row p l) k d u) (pick : Picked p l a t) :
    SameCells l p t u a := by
  have root : d (depth p l) = a (depth p l) :=
    Prod.ext (model.left.symm.trans (words.left.trans pick.left))
      (model.right.symm.trans (words.right.trans pick.right))
  have desc : Issue.Descent (lower l) (Attached.Route.row p l) d a u t :=
    ⟨model.trail,pick.trail,root,words.link,words.lo,words.hi⟩
  have sibling : Lower.sibling (lower l) (Attached.Route.row p l) 0 a =
      Lower.sibling (lower l) (Attached.Route.row p l) 0 d := by
    unfold Lower.sibling
    rw [desc.pairs 0 (Nat.zero_le _)]
  refine ⟨words.left.symm,words.right.symm,?_,?_,?_⟩
  · intro j hj
    have ptr : Lower.chosen (lower l) (Attached.Route.row p l) (j+1) a =
        Lower.chosen (lower l) (Attached.Route.row p l) (j+1) d := by
      unfold Lower.chosen
      rw [desc.pairs (j+1) hj]
    rw [ptr]
    exact (words.link j hj).symm
  · rw [sibling]
    exact words.lo.symm
  · rw [sibling]
    exact words.hi.symm

theorem Selected.cells {h : Hash} {v : MachineState} {target : ℕ}
    {chosen : Place} {qs : List Query}
    (sel : Selected h v l target chosen p u d qs) (words : SameCells l p u t d) :
    ∀ a, Picked p l a t → SameCells l p t u a :=
  fun _ pick => words.reverse sel.pathData pick

#print axioms SameCells.reverse
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
