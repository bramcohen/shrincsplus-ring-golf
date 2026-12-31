import HT3GrandchildSeek2752

/-! Keygen and signer from the last grandchild. The number of frame-4
survivors is an output of the first batch, and no survivor count is
needed to price the rest of the tree. -/
namespace Alias29.U2752.HT3.Grandchild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w small survivors read_congr)
open TopCombine (loc)
open Before (Initial Slots Incoming)
open PendingRead (cur Address Ready)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1900000

variable {s t u v : MachineState} {im : Image} {b ra : Word}
variable {init before : MachineState} {n i j : Nat}
open Keygen.RootPackets (Pair)
open PendingRead (Ended Run)
open Alias29.Images.Pk (root)
open OracleComp

variable {z : Sizes}

structure Installed (s : MachineState) (ra : Word) : Prop where
  initial : Initial s ra
  previous : ∃ init before, Frames.Heap 823 init before ∧ Same before s

/-- This count is absent from the right-batch comparison count and
the uniform bound on the subsequent frame-2 loop. -/
theorem same_limit (z : Sizes) (j : Nat) (le : j ≤ 1492) :
    PendingRead.limit (z.pack j le) = PendingRead.limit (z.pack 0 (by decide)) := rfl

def tail (z : Sizes) := dispatch z + PendingRead.limit (z.pack 0 (by decide))
def limit (z : Sizes) := Loop.budget z.layout 1492 + tail z

theorem continueAt (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (p : Installed s ra) (a : Input s z) (closed : Closed s z) (w : MachineState × Items) :
    ∃ tree : OracleComp HashSpec (Option Pair),
      ∀ c, Loop.Batch im b z.layout 0x92080 256 s w.1 w.2 c →
        SimRun im w.1 tree (tail z) (Ended ra (21549-z.k)) := by
  by_cases ok : ∃ c, Loop.Batch im b z.layout 0x92080 256 s w.1 w.2 c
  · obtain ⟨_,out⟩ := ok
    obtain ⟨init,before,heap,same⟩ := p.previous
    obtain ⟨pc,v,mem⟩ := transfer heap same p.initial a out
    obtain ⟨u,st,dest,q,_⟩ := seek code pc v (mem.closed closed)
    have later := PendingRead.reach code ret dest q.initial q.input q.ready
    rw [same_limit] at later
    obtain ⟨tree,sim⟩ := Run.pre st later le_rfl
    exact ⟨tree,fun _ _ => sim⟩
  · exact ⟨pure none,fun c out => False.elim (ok ⟨c,out⟩)⟩

theorem reach (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (p : Installed s ra) (a : Input s z) (closed : Closed s z) :
    Run im s ra (limit z) (23041-z.k) := by
  obtain ⟨init,before,heap,same⟩ := p.previous
  obtain ⟨eval,sim⟩ := Last.batch code pc (a.batch p.initial (header heap same))
  choose next valid using continueAt code ret p a closed
  have both := SimRun.bind (ideal₂ := next) (m₂ := tail z)
    (P₂ := fun _ _ _ => Ended ra (21549-z.k)) sim
    (by rintro _ w c ⟨rfl,out⟩ _; exact valid w c out)
  refine ⟨_,both.conseq le_rfl ?_⟩
  rintro t x _ ⟨u,w,c,d,⟨_,first⟩,_,last,_,rfl⟩ _
  have lo : c.blocks ≤ 1492 := first.blocks
  have := last.blocks
  have := z.two
  refine ⟨last.pc,last.status,last.nodes,?_,?_,?_⟩
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add,first.calls,last.calls]
  · simp only [ExecCost.add,first.cycles,last.price]; omega

theorem signer (pc : s.pc = 0x5cb8) (p : Installed s 0x1010) (a : Input s z)
    (closed : Closed s z) : Run Signer.image s 0x1010 (limit z) (23041-z.k) :=
  reach Matched.signer TopCall.signer pc p a closed

def steps (z : Sizes) := limit z + (94+3) + 1
def ordinary (z : Sizes) := limit z + 17*(23041-z.k) + 95

def Done (z : Sizes) (e : Execution) (pk : PublicKey) (blocks calls : Nat) :=
  e.exit = .success ∧ readBuffer e.state images2752.layout.publicKey 16 = pk ∧
  e.compressions = blocks ∧ 3 ≤ blocks ∧ blocks ≤ 23044-z.k ∧ calls = blocks ∧
  e.cycles ≤ 130*blocks + ordinary z

theorem run (pc : s.pc = 0x15f8) (p : Installed s 0x1020) (a : Input s z)
    (closed : Closed s z) :
    ∃ tree : OracleComp HashSpec (Option Pair), ∀ fuel, steps z ≤ fuel →
      ExecSim (Done z) (Riscv.execute Keygen.Image2752.image fuel s)
        (tree >>= fun x => root (x.getD (0,0))) := by
  obtain ⟨tree,sim⟩ := reach Matched.keygen TopCall.keygen pc p a closed
  refine ⟨tree,fun fuel enough => ?_⟩
  have result := SimRun.bind (ideal₂ := fun x => root (x.getD (0,0))) (m₂ := 94+3)
    (P₂ := fun _ _ _ => Keygen.Final images2752 3 94) sim (by
      intro t x c out _
      exact (Keygen.Image2752.finish (images2752.image .sign) Verifier.image t _ out.pc out.nodes).sim)
  refine result.halt enough ?_
  rintro t pk _ ⟨_,_,c,q,first,le,⟨⟨op,mode,ok,key⟩,nb,nc,cy⟩,_,rfl⟩ _
  have := first.blocks
  have := first.calls
  have := first.price
  have := z.two
  refine ⟨op,mode,?_,key,rfl,?_,?_,?_,?_⟩
  · simp [ok]
  all_goals simp only [ExecCost.add,ordinary]; omega

theorem keygen_bound (pc : s.pc = 0x15f8) (p : Installed s 0x1020) (a : Input s z)
    (closed : Closed s z) (hash : Hash) (fuel : Nat) :
    (evalWithAnswerFn hash (Riscv.execute Keygen.Image2752.image fuel s)).compressions ≤
      23044-z.k := by
  obtain ⟨_,proof⟩ := run pc p a closed
  obtain ⟨_,_,eq,_,upper,_⟩ := (proof (fuel+steps z) (by omega)).eval hash
  exact (evaluated_execute_mono _ hash fuel s (steps z)).2.trans (eq.le.trans upper)

theorem installed_bound (pc : s.pc = 0x1158) (link : s.getMem 0xb2000 = 0x1020) :
    ∃ t u k c, Steps Keygen.Image2752.image s 9 9 t ∧ TopCall.Ports 0x1148 s t ∧
      Steps Keygen.Image2752.image t k c u ∧ k ≤ c ∧ c ≤ 60915 ∧
      Frames.Exit 0x117c t u ∧ Initial u 0x1020 ∧
      ∀ v z, Before.Preserved u v → Same u v → v.pc = 0x15f8 → Input v z → Closed v z →
        ∀ hash fuel, (evalWithAnswerFn hash (Riscv.execute Keygen.Image2752.image fuel v)).compressions
          ≤ 23044-z.k := by
  obtain ⟨t,u,k,c,ports,h,frames,le,bound,exit,ready⟩ :=
    Before.install TopCall.keygen Frames.keygen_at pc link
  exact ⟨t,u,k,c,ports,h,frames,le,bound,exit,ready,fun _ _ keep same here a closed =>
    keygen_bound here ⟨ready.move keep,t,u,exit.heap,same⟩ a closed⟩

#print axioms reach
#print axioms signer
#print axioms run
#print axioms keygen_bound
#print axioms installed_bound
end Alias29.U2752.HT3.Grandchild
