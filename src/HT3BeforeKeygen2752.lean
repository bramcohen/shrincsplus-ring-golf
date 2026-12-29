import HT3BeforePair2752

/-! Count all hashes from full on the right child through the actual
keygen HALT. Higher fuel suffices for termination. Lower fuel may
truncate anywhere, including at a hash instruction. -/
namespace Alias29.U2752.HT3.Before
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w small survivors read_congr)
open TopCombine (loc)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1250000

variable {s t u v : MachineState} {im : Image} {b ra : Word}
open OracleComp
open Keygen.RootPackets (Pair)
open Alias29.Images.Pk (root)

variable {z : Counts} {fuel : Nat}

def steps (z : Counts) := limit z + (94+3) + 1
def ordinary (z : Counts) := limit z + 17*14366 + 95

def Done (z : Counts) (e : Execution) (pk : PublicKey) (blocks calls : Nat) :=
  e.exit = .success ∧ readBuffer e.state images2752.layout.publicKey 16 = pk ∧
  e.compressions = blocks ∧ 3 ≤ blocks ∧ blocks ≤ 14369 ∧ calls = blocks ∧
  e.cycles ≤ 130*blocks + ordinary z

theorem run (pc : s.pc = 0x15f8) (h : Initial s 0x1020) (a : Incoming s z)
    (closed : Closed s z) :
    ∃ tree : OracleComp HashSpec (Option Pair), ∀ fuel, steps z ≤ fuel →
      ExecSim (Done z) (Riscv.execute Keygen.Image2752.image fuel s)
        (tree >>= fun x => root (x.getD (0,0))) := by
  obtain ⟨tree,sim⟩ := reach Matched.keygen TopCall.keygen pc h a closed
  refine ⟨tree,fun fuel enough => ?_⟩
  have tail := SimRun.bind (ideal₂ := fun x => root (x.getD (0,0))) (m₂ := 94+3)
    (P₂ := fun _ _ _ => Keygen.Final images2752 3 94) sim (by
      intro t x c out _
      exact (Keygen.Image2752.finish (images2752.image .sign) Verifier.image t _ out.pc out.nodes).sim)
  refine tail.halt enough ?_
  rintro t pk _ ⟨_,_,c,d,first,le,⟨⟨op,mode,ok,key⟩,nb,nc,cy⟩,_,rfl⟩ _
  have := first.blocks
  have := first.calls
  have := first.price
  refine ⟨op,mode,?_,key,rfl,?_,?_,?_,?_⟩
  · simp [ok]
  all_goals simp only [ExecCost.add,ordinary]; omega

theorem finished (pc : s.pc = 0x15f8) (h : Initial s 0x1020) (a : Incoming s z)
    (closed : Closed s z) (hash : Hash) (enough : steps z ≤ fuel) :
    let e := evalWithAnswerFn hash (Riscv.execute Keygen.Image2752.image fuel s)
    e.exit = .success ∧ 3 ≤ e.compressions ∧ e.compressions ≤ 14369 ∧
      e.cycles ≤ 130*e.compressions + ordinary z := by
  obtain ⟨_,proof⟩ := run pc h a closed
  obtain ⟨ok,_,eq,lo,hi,_,cy⟩ := (proof fuel enough).eval hash
  exact ⟨ok,eq.symm ▸ lo,eq.symm ▸ hi,eq.symm ▸ cy⟩

theorem keygen_bound (pc : s.pc = 0x15f8) (h : Initial s 0x1020) (a : Incoming s z)
    (closed : Closed s z) (hash : Hash) (fuel : Nat) :
    (evalWithAnswerFn hash (Riscv.execute Keygen.Image2752.image fuel s)).compressions ≤ 14369 := by
  have high := finished pc h a closed hash (show steps z ≤ fuel + steps z by omega)
  exact (evaluated_execute_mono _ hash fuel s (steps z)).2.trans high.2.2.1

/-- Tie the initial frame readback to the later compression estimate.
The intervening traversal still has to establish Preserved, Incoming
and Closed when it reaches frame 3. -/
theorem installed_bound (pc : s.pc = 0x1158) (link : s.getMem 0xb2000 = 0x1020) :
    ∃ t u k c, Steps Keygen.Image2752.image s 9 9 t ∧ TopCall.Ports 0x1148 s t ∧
      Steps Keygen.Image2752.image t k c u ∧ k ≤ c ∧ c ≤ 60915 ∧
      Frames.Exit 0x117c t u ∧ Initial u 0x1020 ∧
      ∀ v z, Preserved u v → v.pc = 0x15f8 → Incoming v z → Closed v z →
        ∀ hash fuel, (evalWithAnswerFn hash (Riscv.execute Keygen.Image2752.image fuel v)).compressions
          ≤ 14369 := by
  obtain ⟨t,u,k,c,ports,h,frames,le,bound,exit,ready⟩ :=
    install TopCall.keygen Frames.keygen_at pc link
  exact ⟨t,u,k,c,ports,h,frames,le,bound,exit,ready,
    fun _ _ keep here a closed => keygen_bound here (ready.move keep) a closed⟩

#print axioms run
#print axioms finished
#print axioms keygen_bound
#print axioms installed_bound
end Alias29.U2752.HT3.Before
