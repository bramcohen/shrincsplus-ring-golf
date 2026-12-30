import SignLogPathCalls2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Attached (Layer Inputs resultPC lower)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {h : Hash} {v s t u : MachineState} {l : Layer}
    {i j k k' r target : ℕ} {a d : Lower.Pairs} {chosen : Place}

theorem selected_target
    (pick : Prefix image h (stop l) (start v chosen target l) t i)
    (actual : Inputs l r k a s) (model : Inputs l r k' d t)
    (pc : s.pc = resultPC l) (pc' : t.pc = resultPC l)
    (hit : s.getReg .x10 = 1) (hit' : t.getReg .x10 = 1)
    (left : s.getReg .x17 = t.getReg .x17) (right : s.getReg .x18 = t.getReg .x18)
    (mem : ∀ q, Lower.Cell q → s.getMem q = t.getMem q ∧
      s.getMem (q+8) = t.getMem (q+8) ∧ s.getMem (q+16) = t.getMem (q+16))
    (room : i + (684 * Lower.depth (lower l) r + 682) ≤ CYCLE_LIMIT)
    (path : TreePath h l s u j) (small : j ≤ CYCLE_LIMIT) :
    readTarget u = readTarget (evalWithAnswerFn h (run v l target chosen)).1 := by
  have root : a (Lower.depth (lower l) r) = d (Lower.depth (lower l) r) :=
    Prod.ext (actual.left.symm.trans (left.trans model.left))
      (actual.right.symm.trans (right.trans model.right))
  have descent := Descent.same actual.trail model.trail root mem
  obtain ⟨x,n,px,nx,ox⟩ := PathWindow.cut h actual pc hit
  obtain ⟨y,m,py,my,oy⟩ := PathWindow.cut h model pc' hit'
  have total : TreePath h l (start v chosen target l) y (i+m) :=
    ⟨pick.trans py.path,py.pc⟩
  have ex : u = x := (path.result small).1.symm.trans (px.result (by omega)).1
  have ey : (evalWithAnswerFn h (run v l target chosen)).1 = y :=
    (total.result (by omega)).1
  rw [ex,ey]
  exact descent.target ox oy

end Alias29.U2752.SignerLog.Scan.TargetStages.Issue
