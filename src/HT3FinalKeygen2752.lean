import HT3FinalPair2752
import EvaluatedExecuteMono

/-! Compression bound from full on the last child, for every fuel.
The structural price separately bounds the steps needed for completion.
It need not fit the contest cycle limit. -/
namespace Alias29.U2752.HT3.Last
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Keygen.RootPackets (Pair)
open Alias29.Images.Pk (root)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

variable {s : MachineState} {g : Loop.Layout} {m n d fuel : Nat}

def steps (g : Loop.Layout) (n : Nat) := limit g n + (94+3) + 1
def ordinary (g : Loop.Layout) (n : Nat) := limit g n + 17*g.cap + 95

theorem keygen (pc : s.pc = 0x15f8) (h : Loop.Input g 0x92040 m s)
    (ctx : Context s g 0x1020 d n) :
    ∃ tree : OracleComp HashSpec (Option Pair),
      SimRun Keygen.Image2752.image s tree (limit g n) (fun t x c =>
        Exit Keygen.Image2752.image 0x1148 0x1020 g m n s t x c ∧
        Keygen.FinalPath images2752 t (root (x.getD (0,0))) 3 94) := by
  obtain ⟨tree,run⟩ := reach Matched.keygen TopCall.keygen pc h ctx
  refine ⟨tree,run.conseq le_rfl ?_⟩
  intro t x c out _
  exact ⟨out,Keygen.Image2752.finish (images2752.image .sign) Verifier.image t _ out.pc out.nodes⟩

def Done (g : Loop.Layout) (n : Nat) (e : Execution) (pk : PublicKey) (blocks calls : Nat) :=
  e.exit = .success ∧ readBuffer e.state images2752.layout.publicKey 16 = pk ∧
  e.compressions = blocks ∧ 3 ≤ blocks ∧ blocks ≤ g.cap+3 ∧ calls = blocks ∧
  e.cycles ≤ 130*blocks + ordinary g n

theorem run (pc : s.pc = 0x15f8) (h : Loop.Input g 0x92040 m s)
    (ctx : Context s g 0x1020 d n) :
    ∃ tree : OracleComp HashSpec (Option Pair), ∀ fuel, steps g n ≤ fuel →
      ExecSim (Done g n) (Riscv.execute Keygen.Image2752.image fuel s)
        (tree >>= fun x => root (x.getD (0,0))) := by
  obtain ⟨tree,run⟩ := keygen pc h ctx
  refine ⟨tree,fun fuel enough => ?_⟩
  have tail := SimRun.bind (ideal₂ := fun x => root (x.getD (0,0))) (m₂ := 94+3)
    (P₂ := fun _ _ _ => Keygen.Final images2752 3 94) run
    (by rintro _ _ _ ⟨_,path⟩ _; exact path.sim)
  refine tail.halt enough ?_
  rintro t pk _ ⟨_,_,c,a,⟨first,_⟩,le,⟨⟨op,mode,ok,read⟩,nb,nc,cy⟩,_,rfl⟩ _
  have := first.blocks
  have := first.calls
  have := first.price
  refine ⟨op,mode,?_,read,rfl,?_,?_,?_,?_⟩
  · simp [ok]
  all_goals simp only [ExecCost.add,ordinary]; omega

theorem finished (pc : s.pc = 0x15f8) (h : Loop.Input g 0x92040 m s)
    (ctx : Context s g 0x1020 d n) (hash : Hash) (enough : steps g n ≤ fuel) :
    let e := evalWithAnswerFn hash (Riscv.execute Keygen.Image2752.image fuel s)
    e.exit = .success ∧ 3 ≤ e.compressions ∧ e.compressions ≤ g.cap+3 ∧
      e.cycles ≤ 130*e.compressions + ordinary g n := by
  obtain ⟨_,proof⟩ := run pc h ctx
  obtain ⟨ok,_,eq,lo,hi,_,cy⟩ := (proof fuel enough).eval hash
  exact ⟨ok,eq.symm ▸ lo,eq.symm ▸ hi,eq.symm ▸ cy⟩

/-- No cycle or termination hypothesis. The result applies even if
fuel runs out in the middle of the final batch or key packing. -/
theorem compressions (pc : s.pc = 0x15f8) (h : Loop.Input g 0x92040 m s)
    (ctx : Context s g 0x1020 d n) (hash : Hash) (fuel : Nat) :
    (evalWithAnswerFn hash (Riscv.execute Keygen.Image2752.image fuel s)).compressions ≤
      g.cap+3 := by
  have high := finished pc h ctx hash (show steps g n ≤ fuel + steps g n by omega)
  exact (evaluated_execute_mono _ hash fuel s (steps g n)).2.trans high.2.2.1

#print axioms keygen
#print axioms run
#print axioms finished
#print axioms compressions
end Alias29.U2752.HT3.Last
