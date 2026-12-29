import SignLogHT3FixedRun2752
import HT3PendingKeygen2752

/-! See docs/reduction/SignLogHT3FixedPending2752.md. Adapted from HT3PendingLoop2752. -/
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
open Keygen.RootPackets (Pair Nodes)
open TopHash

theorem fixed_finish (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (v : AtTwo s ra z n) :
    FixedBatch.Run im s ra 113175002102 (7183 + (7183-z.k)) := by
  have h := v.headers.left v.control v.pending v.frame (by rw [v.mode]; decide)
  have ctx : Last.Context s z.two ra 0x1ae7f8 n :=
    ⟨rfl,le_rfl,v.control.root,v.control.link,v.headers.root,v.headers.out3,v.used,
      show 0x1373fc ≤ 0x1ae7f8 by decide,v.right⟩
  intro hash
  obtain ⟨t,x,c,r,le,path⟩ := FixedBatch.last code ret pc h ctx hash
  exact ⟨t,x,c,⟨r.pc,r.status,r.nodes,r.blocks.trans (Nat.le_add_right 7183 _),r.calls,r.price⟩,
    le.trans (last_limit z v.size),path⟩

theorem fixed_request (code : Matched.Blocks im b) (pc : s.pc = loc b 240)
    (v : AtTwo s ra z n) (pair : PairReady s) (room : z.k < 7183) (limit : Nat)
    (next : ∀ (a : BitVec 256) t, Matched.Inserted b s t a z.k 524288 →
      FixedBatch.Run im t ra limit (7183+(7183-(z.k+1)))) :
    FixedBatch.Run im s ra (14+(50318+limit)) (7183+(7183-z.k)) := by
  have eq : 7183+(7183-z.k) = 1 + (7183+(7183-(z.k+1))) := by omega
  rw [eq]
  exact FixedBatch.request_table code pc (table v).1 pair z.left limit _ next

theorem fixed_loop (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 141) (v : AtTwo s ra z n) (a : Ready s) (fuel : Nat)
    (le : rank s z ≤ fuel) : FixedBatch.Run im s ra (budget fuel) (7183+(7183-z.k)) := by
  induction fuel using Nat.strong_induction_on generalizing s z with
  | h fuel ih =>
    by_cases closed : Before.Closed s z
    · obtain ⟨t,st,here,two,_⟩ := Before.seek v code pc closed
      have : Before.dispatch z ≤ 25 := by unfold Before.dispatch; split <;> decide
      exact FixedBatch.Run.pre st (fixed_finish code ret here two) (by unfold budget; omega)
    obtain ⟨lt,room⟩ := need a closed
    obtain ⟨u,k,front,short,f,d,eq,dest⟩ := prepare code pc v a closed
    rcases dest with full|⟨start,r⟩
    · exact FixedBatch.Run.pre front (fixed_finish code ret full f) (by unfold budget; omega)
    obtain ⟨t,m,scan,bound,two,ready,act⟩ := row code start f d r
    unfold rank at le
    have pos : fuel-1 < fuel := by omega
    rcases act with ⟨here,inc⟩|⟨here,same,pair⟩
    · exact FixedBatch.Run.pre (front.trans scan)
        (ih _ pos here two ready (by unfold rank; omega)) (by unfold budget; omega)
    refine FixedBatch.Run.pre (front.trans scan)
      (fixed_request code here two pair room (budget (fuel-1)) ?_) (by unfold budget; omega)
    intro ans q out
    obtain ⟨next,live,data,mark⟩ := inserted two ready room out
    exact ih _ pos next live data (by unfold rank; change 2984-step q + (7183-(z.k+1)) ≤ _; omega)

theorem fixed_reach (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (h : Before.Initial s ra) (a : Before.Incoming s z) (d : Ready s) :
    FixedBatch.Run im s ra (limit z) (21549-z.k) := by
  have price : 21549-z.k = z.three.cap + (7183+(7183-z.k)) := by
    change _ = 7183 + (7183+(7183-z.k))
    have := z.left
    omega
  rw [price]
  refine FixedBatch.Run.batch_then code pc (h.right a) ?_
  intro t ys c out
  obtain ⟨here,v,mem⟩ := Before.transfer h a out
  have := z.left
  exact fixed_loop code ret here v (d.right mem) (2984+7183-z.k) (by unfold rank; omega)

#print axioms fixed_finish
#print axioms fixed_loop
#print axioms fixed_reach
end Alias29.U2752.HT3.PendingRead
