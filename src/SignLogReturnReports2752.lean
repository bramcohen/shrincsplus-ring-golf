import SignLogTreeReports2752
import SignLogPathCalls2752

/-! See docs/reduction/SignLogReturnReports2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.KeygenPath (selfRunUntil queryTrace)
open Alias29.U2752.Signer.Scan
open Attached (Layer lower resultPC Inputs)
open Attached.Route (Request Report cursor depth)
open Uniform2752.Digest (Place)
open Issue (Prefix TracePrefix TreePath Descent)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def allowance (p : Place) (l : Layer) := 684 * depth p l + 682

structure Selected (h : Hash) (v : MachineState) (l : Layer) (target : ℕ)
    (place path : Place) (t : MachineState) (pairs : Lower.Pairs) (qs : List Query) : Prop where
  prefixRun : ∃ j, Prefix image h (stop l) (start v place target l) t j ∧
    TracePrefix h (stop l) (start v place target l) t j qs ∧ j + allowance path l ≤ CYCLE_LIMIT
  back : t.pc = resultPC l
  hit : t.getReg .x10 = 1
  pathData : Inputs l (Attached.Route.row path l) (cursor path l) pairs t

structure SameCells (l : Layer) (p : Place) (t u : MachineState) (a : Lower.Pairs) : Prop where
  left : t.getReg .x17 = u.getReg .x17
  right : t.getReg .x18 = u.getReg .x18
  link : ∀ j, j < depth p l →
    t.getMem (Lower.chosen (lower l) (Attached.Route.row p l) (j+1) a + 16) =
      u.getMem (Lower.chosen (lower l) (Attached.Route.row p l) (j+1) a + 16)
  lo : t.getMem (Lower.sibling (lower l) (Attached.Route.row p l) 0 a) =
    u.getMem (Lower.sibling (lower l) (Attached.Route.row p l) 0 a)
  hi : t.getMem (Lower.sibling (lower l) (Attached.Route.row p l) 0 a + 8) =
    u.getMem (Lower.sibling (lower l) (Attached.Route.row p l) 0 a + 8)

variable {h : Hash} {v w s t u old decoded : MachineState} {l : Layer}
    {p base chosen : Place} {i j b n k target : ℕ} {a d : Lower.Pairs} {qs : List Query}

theorem Selected.finish (sel : Selected h v l target chosen p u d qs) :
    (evalWithAnswerFn h (run v l target chosen)).1.pc = successPC l ∧
    queryTrace h (run v l target chosen) = qs ∧
    Lower.Output (lower l) (Attached.Route.row p l) (cursor p l) d u
      (evalWithAnswerFn h (run v l target chosen)).1 := by
  obtain ⟨i,pre,trace,cap⟩ := sel.prefixRun
  obtain ⟨y,j,path,cost,out⟩ := PathWindow.cut h sel.pathData sel.back sel.hit
  change j ≤ allowance p l at cost
  have eq : (evalWithAnswerFn h (run v l target chosen)).1 = y :=
    congrArg Prod.fst ((pre.trans path.path).finish (.inl (.inl path.pc))
      (by omega : i+j ≤ CYCLE_LIMIT))
  refine ⟨by rw [eq,path.pc],Issue.through_result trace sel.pathData sel.back sel.hit
    (by omega),?_⟩
  rw [eq]
  exact out

theorem same_target (req : Request retryExtra old decoded p n k l s)
    (rep : Report retryExtra p l s t) (hit : t.getReg .x10 = 1)
    (sel : Selected h v l target chosen p u d qs)
    (same : ∀ a, Attached.Route.Picked p l a t → SameCells l p t u a)
    (path : TreePath h l t w j) :
    readTarget w = readTarget (evalWithAnswerFn h (run v l target chosen)).1 := by
  obtain ⟨cur,a,pick⟩ := rep.selected hit
  have inputs := pick.inputs (req.toSaved.move rep.frame rep.base) (cur.trans req.cursor)
  have cells := same a pick
  have eq : a (depth p l) = d (depth p l) :=
    Prod.ext (pick.left.symm.trans (cells.left.trans sel.pathData.left))
      (pick.right.symm.trans (cells.right.trans sel.pathData.right))
  have descend : Descent (lower l) (Attached.Route.row p l) a d t u :=
    ⟨pick.trail,sel.pathData.trail,eq,cells.link,cells.lo,cells.hi⟩
  obtain ⟨z,r,walk,_,out⟩ := PathWindow.cut h inputs rep.back hit
  have back : w = z := congrArg Prod.fst
    ((path.path.finish (.inl (.inl path.pc)) (Nat.le_max_left j r)).symm.trans
     (walk.path.finish (.inl (.inl walk.pc)) (Nat.le_max_right j r)))
  rw [back]
  exact descend.target out sel.finish.2.2

theorem base_zero (pre : Prefix image h (stop l) (start v base target l) t i)
    (pc : t.pc = resultPC l) (zero : t.getReg .x10 = 0) (room : i + 4 ≤ CYCLE_LIMIT) :
    (evalWithAnswerFn h (run v l target base)).1.pc ≠ successPC l := by
  have caller : t.pc = (lowerRow l).caller := pc.trans (by cases l <;> rfl)
  obtain ⟨z,steps,here,_,_⟩ := (lowerRow l).stopped_zero h t caller zero
  rw [show (lowerRow l).test = stop l by cases l <;> rfl] at steps
  have miss : z.pc = missPC l := here.trans (by cases l <;> rfl)
  have eq : (evalWithAnswerFn h (run v l target base)).1 = z :=
    congrArg Prod.fst ((pre.trans steps).finish (.inl (.inr (.inl miss))) room)
  rw [eq,miss]
  cases l <;> decide

theorem reports_of_returns (req : Request retryExtra old decoded p n k l s)
    (path : Prefix image h (stop l) s t i) (rep : Report retryExtra p l s t)
    (cost : i + allowance p l ≤ b)
    (casesAtReturn :
      (t.getReg .x10 = 0 ∧ ∃ y j, Prefix image h (stop l) (start v base target l) y j ∧
        y.pc = resultPC l ∧ y.getReg .x10 = 0 ∧ j+4 ≤ CYCLE_LIMIT) ∨
      (t.getReg .x10 = 1 ∧ ∃ y u a d qs rs,
        Selected h v l target base base y a qs ∧ Selected h v l target chosen p u d rs ∧
        (∀ q ∈ rs, q ∈ qs) ∧
        (∀ f, Attached.Route.Picked p l f t → SameCells l p t u f))) :
    Reports h v s l target p base chosen b := by
  refine ⟨t,i,path,rep,?_,?_,cost⟩
  · intro hit
    rcases casesAtReturn with ⟨_,y,j,pre,pc,zero,room⟩ | ⟨one,y,u,a,d,qs,rs,x,z,sub,same⟩
    · exact absurd hit (base_zero pre pc zero room)
    · refine ⟨one,?_,fun _ _ route _ => same_target req rep one z same route⟩
      rw [z.finish.2.1,x.finish.2.1]
      exact sub
  · intro miss
    rcases casesAtReturn with ⟨zero,_⟩ | ⟨_,y,u,a,d,qs,rs,x,_⟩
    · exact zero
    · exact absurd x.finish.1 miss

end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
