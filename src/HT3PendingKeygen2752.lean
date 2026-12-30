import HT3PendingLoop2752

/-! Compose the complete right batch with pending reads on frame 2,
the left batch, root selection and the keygen continuation. -/
namespace Alias29.U2752.HT3.PendingRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w small survivors read_congr)
open TopCombine (loc)
open Before (AtTwo Counts)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1900000

variable {s t u v : MachineState} {im : Image} {b ra : Word}
variable {z : Counts} {n i j : Nat}
open Before (Initial Incoming Preserved)
open Keygen.RootPackets (Pair)
open Alias29.Images.Pk (root)
open OracleComp

/-- Read the two installed child starts and check lengths by the
COMPLETE words. The saved cursor, if live, can be at the row end. -/
theorem ready_of_lengths {init before : MachineState}
    (heap : Frames.Heap 823 init before)
    (four : read s 0x92100 = read before 0x92100)
    (five : read s 0x92140 = read before 0x92140)
    (hi : i ≤ 1492) (hj : j ≤ 1492)
    (left : read s 0x9212c = read s 0x92100 + 32*i)
    (right : read s 0x9216c = read s 0x92140 + 32*j)
    (bound : step s ≤ 2984)
    (cursor : cur s = 0 ∨ (step s < 2984 ∧ Address (cur s))) : Ready s := by
  have x : read s 0x92100 = 0x1bc870 :=
    four.trans (congrArg BitVec.toNat (heap.readback 4 (by decide) (by decide)).start)
  have y : read s 0x92140 = 0x1d6c10 :=
    five.trans (congrArg BitVec.toNat (heap.readback 5 (by decide) (by decide)).start)
  have sub (p k : Nat) : w (p+32*k) - w p = w (32*k) := by
    rw [BitVec.sub_eq_iff_eq_add,BitVec.add_comm]
    exact (bv_ofNat_add _ _).symm
  refine ⟨⟨by rw [x]; unfold Address; decide,by rw [y]; unfold Address; decide,
    by rw [left,x]; unfold Address; omega,by rw [right,y]; unfold Address; omega,?_⟩,
    bound,cursor⟩
  rw [Before.total,left,right,sub,sub,BitVec.toNat_ushiftRight,BitVec.toNat_add,
    small (by omega),small (by omega),Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]
  omega

def limit (z : Counts) := Loop.budget z.three 7183 + budget (2984+7183-z.k)

private theorem continueAt (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (h : Initial s ra) (a : Incoming s z) (d : Ready s) (w : MachineState × Items) :
    ∃ tree : OracleComp HashSpec (Option Pair),
      ∀ c, Loop.Batch im b z.three 0x92040 524288 s w.1 w.2 c →
        SimRun im w.1 tree (budget (2984+7183-z.k)) (Ended ra (7183+(7183-z.k))) := by
  by_cases ok : ∃ c, Loop.Batch im b z.three 0x92040 524288 s w.1 w.2 c
  · obtain ⟨_,out⟩ := ok
    obtain ⟨pc,v,mem⟩ := Before.transfer h a out
    have := z.left
    obtain ⟨tree,sim⟩ := loop code ret pc v (d.right mem) (2984+7183-z.k) (by unfold rank; omega)
    exact ⟨tree,fun _ _ => sim⟩
  · exact ⟨pure none,fun c out => False.elim (ok ⟨c,out⟩)⟩

theorem reach (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (h : Initial s ra) (a : Incoming s z) (d : Ready s) :
    Run im s ra (limit z) (21549-z.k) := by
  obtain ⟨eval,sim⟩ := Last.batch code pc (h.right a)
  choose next valid using continueAt code ret h a d
  have both := SimRun.bind (ideal₂ := next) (m₂ := budget (2984+7183-z.k))
    (P₂ := fun _ _ _ => Ended ra (7183+(7183-z.k))) sim
    (by rintro _ w c ⟨rfl,out⟩ _; exact valid w c out)
  refine ⟨_,both.conseq le_rfl ?_⟩
  rintro t x _ ⟨u,w,c,c',⟨_,first⟩,_,last,_,rfl⟩ _
  have lo : c.blocks ≤ 7183 := first.blocks
  have := last.blocks
  have := z.left
  refine ⟨last.pc,last.status,last.nodes,?_,?_,?_⟩
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add,first.calls,last.calls]
  · simp only [ExecCost.add,first.cycles,last.price]; omega

theorem signer (pc : s.pc = 0x5cb8) (h : Initial s 0x1010) (a : Incoming s z)
    (d : Ready s) : Run Signer.image s 0x1010 (limit z) (21549-z.k) :=
  reach Matched.signer TopCall.signer pc h a d

def steps (z : Counts) := limit z + (94+3) + 1
def ordinary (z : Counts) := limit z + 17*(21549-z.k) + 95

def Done (z : Counts) (e : Execution) (pk : PublicKey) (blocks calls : Nat) :=
  e.exit = .success ∧ readBuffer e.state images2752.layout.publicKey 16 = pk ∧
  e.compressions = blocks ∧ 3 ≤ blocks ∧ blocks ≤ 21552-z.k ∧ calls = blocks ∧
  e.cycles ≤ 130*blocks + ordinary z

theorem run (pc : s.pc = 0x15f8) (h : Initial s 0x1020) (a : Incoming s z)
    (d : Ready s) :
    ∃ tree : OracleComp HashSpec (Option Pair), ∀ fuel, steps z ≤ fuel →
      ExecSim (Done z) (Riscv.execute Keygen.Image2752.image fuel s)
        (tree >>= fun x => root (x.getD (0,0))) := by
  obtain ⟨tree,sim⟩ := reach Matched.keygen TopCall.keygen pc h a d
  refine ⟨tree,fun fuel enough => ?_⟩
  have tail := SimRun.bind (ideal₂ := fun x => root (x.getD (0,0))) (m₂ := 94+3)
    (P₂ := fun _ _ _ => Keygen.Final images2752 3 94) sim (by
      intro t x c out _
      exact (Keygen.Image2752.finish (images2752.image .sign) Verifier.image t _ out.pc out.nodes).sim)
  refine tail.halt enough ?_
  rintro t pk _ ⟨_,_,c,q,first,le,⟨⟨op,mode,ok,key⟩,nb,nc,cy⟩,_,rfl⟩ _
  have := first.blocks
  have := first.calls
  have := first.price
  have := z.left
  refine ⟨op,mode,?_,key,rfl,?_,?_,?_,?_⟩
  · simp [ok]
  all_goals simp only [ExecCost.add,ordinary]; omega

/-- Preserve the cheaper closed case, and permit unfinished work with
the same input shape and explicit bounds on the two child ranges. -/
theorem keygen_bound (pc : s.pc = 0x15f8) (h : Initial s 0x1020) (a : Incoming s z)
    (data : Before.Closed s z ∨ Ready s) (hash : Hash) (fuel : Nat) :
    (evalWithAnswerFn hash (Riscv.execute Keygen.Image2752.image fuel s)).compressions ≤
      21552-z.k := by
  rcases data with closed|ready
  · have := z.left
    exact (Before.keygen_bound pc h a closed hash fuel).trans (by omega)
  obtain ⟨_,proof⟩ := run pc h a ready
  obtain ⟨_,_,eq,_,upper,_⟩ := (proof (fuel+steps z) (by omega)).eval hash
  exact (evaluated_execute_mono _ hash fuel s (steps z)).2.trans (eq.le.trans upper)

theorem installed_bound (pc : s.pc = 0x1158) (link : s.getMem 0xb2000 = 0x1020) :
    ∃ t u k c, Steps Keygen.Image2752.image s 9 9 t ∧ TopCall.Ports 0x1148 s t ∧
      Steps Keygen.Image2752.image t k c u ∧ k ≤ c ∧ c ≤ 60915 ∧
      Frames.Exit 0x117c t u ∧ Initial u 0x1020 ∧
      ∀ v z, Preserved u v → v.pc = 0x15f8 → Incoming v z → (Before.Closed v z ∨ Ready v) →
        ∀ hash fuel, (evalWithAnswerFn hash (Riscv.execute Keygen.Image2752.image fuel v)).compressions
          ≤ 21552-z.k := by
  obtain ⟨t,u,k,c,ports,h,frames,le,bound,exit,ready⟩ :=
    Before.install TopCall.keygen Frames.keygen_at pc link
  exact ⟨t,u,k,c,ports,h,frames,le,bound,exit,ready,
    fun _ _ keep here a data => keygen_bound here (ready.move keep) a data⟩

#print axioms reach
#print axioms signer
#print axioms run
#print axioms keygen_bound
#print axioms installed_bound
end Alias29.U2752.HT3.PendingRead
