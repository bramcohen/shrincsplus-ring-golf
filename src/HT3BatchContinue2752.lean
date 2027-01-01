import HT3PendingLoop2752

/-! Prepend a complete batch to a priced HT3 return. The continuation
is needed only for outputs of that batch and can use the exact list
of filtered pointers and the final machine state. -/
namespace Alias29.U2752.HT3.PendingRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopCombine (loc)
open TopBatch (Items)
open Keygen.RootPackets (Pair)
open Alias29.Images.Pk (root)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1500000

variable {im : Image} {b ra : Word} {g : Loop.Layout} {s : MachineState}
variable {p m bound cap : Nat}

theorem Run.batch_then (code : Matched.Blocks im b) (pc : s.pc = loc b 300)
    (input : Loop.Input g p m s)
    (rest : ∀ t ys c, Loop.Batch im b g p m s t ys c → Run im t ra bound cap) :
    Run im s ra (Loop.budget g g.cap + bound) (g.cap + cap) := by
  have pick (w : MachineState × Items) :
      ∃ tree : OracleComp HashSpec (Option Pair),
        ∀ c, Loop.Batch im b g p m s w.1 w.2 c →
          SimRun im w.1 tree bound (Ended ra cap) := by
    by_cases ok : ∃ c, Loop.Batch im b g p m s w.1 w.2 c
    · obtain ⟨c,out⟩ := ok
      obtain ⟨tree,sim⟩ := rest w.1 w.2 c out
      exact ⟨tree,fun _ _ => sim⟩
    · exact ⟨pure none,fun c out => False.elim (ok ⟨c,out⟩)⟩
  obtain ⟨_,sim⟩ := Last.batch code pc input
  choose next valid using pick
  have both := SimRun.bind (ideal₂ := next) (m₂ := bound)
    (P₂ := fun _ _ _ => Ended ra cap) sim
    (by rintro _ w c ⟨rfl,out⟩ _; exact valid w c out)
  refine ⟨_,both.conseq le_rfl ?_⟩
  rintro t x _ ⟨_,_,_,_,⟨_,first⟩,_,last,_,rfl⟩ _
  refine ⟨last.pc,last.status,last.nodes,Nat.add_le_add first.blocks last.blocks,?_,?_⟩
  · simp only [ExecCost.add,first.calls,last.calls]
  · simp only [ExecCost.add,first.cycles,last.price]; omega

def FinalCost (bound cap : Nat) (e : Execution) (pk : PublicKey) (blocks calls : Nat) :=
  e.exit = .success ∧ readBuffer e.state images2752.layout.publicKey 16 = pk ∧
  e.compressions = blocks ∧ 3 ≤ blocks ∧ blocks ≤ cap+3 ∧ calls = blocks ∧
  e.cycles ≤ 130*blocks + (bound+17*cap+95)

/-- Include the three final packets, public-key write and HALT. -/
theorem Run.keygen_halt (run : Run Keygen.Image2752.image s 0x1020 bound cap) :
    ∃ tree : OracleComp HashSpec (Option Pair), ∀ fuel, bound+98 ≤ fuel →
      ExecSim (FinalCost bound cap) (Riscv.execute Keygen.Image2752.image fuel s)
        (tree >>= fun x => root (x.getD (0,0))) := by
  obtain ⟨tree,sim⟩ := run
  refine ⟨tree,fun fuel enough => ?_⟩
  have finish := SimRun.bind (ideal₂ := fun x => root (x.getD (0,0))) (m₂ := 94+3)
    (P₂ := fun _ _ _ => Keygen.Final images2752 3 94) sim (by
      intro t x c out _
      exact (Keygen.Image2752.finish (images2752.image .sign) Verifier.image t _ out.pc out.nodes).sim)
  refine finish.halt enough ?_
  rintro t pk _ ⟨_,_,c,d,first,le,⟨⟨op,mode,ok,key⟩,nb,nc,cy⟩,_,rfl⟩ _
  have := first.blocks
  have := first.calls
  have := first.price
  refine ⟨op,mode,?_,key,rfl,?_,?_,?_,?_⟩
  · simp [ok]
  all_goals simp only [ExecCost.add]; omega

theorem Run.keygen_bound (run : Run Keygen.Image2752.image s 0x1020 bound cap)
    (hash : Hash) (fuel : Nat) :
    (evalWithAnswerFn hash (Riscv.execute Keygen.Image2752.image fuel s)).compressions ≤
      cap + 3 := by
  obtain ⟨_,proof⟩ := run.keygen_halt
  obtain ⟨_,_,eq,_,upper,_⟩ := (proof (fuel+(bound+98)) (by omega)).eval hash
  exact (evaluated_execute_mono _ hash fuel s (bound+98)).2.trans (eq.le.trans upper)

#print axioms Run.batch_then
#print axioms Run.keygen_halt
#print axioms Run.keygen_bound
end Alias29.U2752.HT3.PendingRead
