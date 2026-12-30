import SignLogHT3SlotRun2752
import SignLogHT3CursorRow2752
import SignLogHT3FixedPending2752

/-! See docs/reduction/SignLogHT3SlotPending2752.md. -/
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

open FixedBatch.Slot (drain)
open CursorCost (credit)

def reserve (s : MachineState) := credit 0x92100 (step s) (cur s) s

theorem reserve_bound (a : Ready s) : reserve s ≤ 2097152 :=
  CursorCost.bounded a.a.2.2 a.b.2.2

theorem reserve_insert {a : BitVec 256} (v : AtTwo s ra z n)
    (out : Matched.Inserted b s t a z.k 524288) : reserve t = reserve s := by
  obtain ⟨mem,_,_,ix,ptr⟩ := preservation v out
  unfold reserve credit
  rw [ix,ptr]
  have same : CursorCost.start 0x92100 (step s) t = CursorCost.start 0x92100 (step s) s := by
    unfold CursorCost.start CursorCost.addr
    split <;> apply mem <;> decide
  rw [same]

theorem slot_finish (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (v : AtTwo s ra z n) :
    FixedBatch.Slot.Run im s ra 1514664305 (7183 + (7183-z.k)) := by
  have h := v.headers.left v.control v.pending v.frame (by rw [v.mode]; decide)
  have ctx : Last.Context s z.two ra 0x1ae7f8 n :=
    ⟨rfl,le_rfl,v.control.root,v.control.link,v.headers.root,v.headers.out3,v.used,
      show 0x1373fc ≤ 0x1ae7f8 by decide,v.right⟩
  intro hash
  obtain ⟨t,x,c,r,hit,le,path⟩ := FixedBatch.Slot.last code ret pc h ctx hash
  obtain ⟨u,ys,_,_,out,_,_,done,_⟩ := r.path
  have saved := (SavedWords.batch out (by change 0x58208 ≤ 0x92080; decide) (by change 0x58208 ≤ 0xc0000; decide)).trans
    (SavedWords.of_mem done.mem)
  refine ⟨t,x,c,⟨r.pc,r.status,r.nodes,r.blocks.trans (Nat.le_add_right 7183 _),r.calls,r.price⟩,
    hit,saved,?_,path⟩
  have left := FixedBatch.Slot.child (g := z.two) rfl z.left z.four z.five
  have root : Last.rootCost z.two.cap n ≤ 412807025 := by
    have := v.size
    change (8*n+6)*7183+15 ≤ _
    omega
  omega

theorem slot_request (code : Matched.Blocks im b) (pc : s.pc = loc b 240)
    (v : AtTwo s ra z n) (pair : PairReady s) (room : z.k < 7183) (limit : Nat)
    (next : ∀ (a : BitVec 256) t, Matched.Inserted b s t a z.k 524288 →
      FixedBatch.Slot.Run im t ra limit (7183+(7183-(z.k+1)))) :
    FixedBatch.Slot.Run im s ra (14+(7*z.k+37+limit)) (7183+(7183-z.k)) := by
  have eq : 7183+(7183-z.k) = 1 + (7183+(7183-(z.k+1))) := by omega
  rw [eq]
  exact FixedBatch.Slot.request_table code pc (table v).1 pair
    (by rw [v.frame]; decide) (by rw [(table v).2.1]; decide) limit _ next

theorem slot_loop (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 141) (v : AtTwo s ra z n) (a : Ready s) (fuel : Nat)
    (le : rank s z ≤ fuel) : FixedBatch.Slot.Run im s ra (drain fuel 7183 z.k (reserve s) + 1514664305) (7183+(7183-z.k)) := by
  induction fuel using Nat.strong_induction_on generalizing s z with
  | h fuel ih =>
    by_cases closed : Before.Closed s z
    · obtain ⟨t,st,here,two,keep⟩ := Before.seek v code pc closed
      have : Before.dispatch z ≤ 25 := by unfold Before.dispatch; split <;> decide
      exact FixedBatch.Slot.Run.pre (.of_mem keep.mem) st (slot_finish code ret here two) (by unfold drain; omega)
    obtain ⟨lt,room⟩ := need a closed
    obtain ⟨u,k,front,short,mem,f,d,eq,dest⟩ := priced_prepare code pc v a closed
    rcases dest with full|⟨start,r,bill⟩
    · exact FixedBatch.Slot.Run.pre (.of_mem mem) front (slot_finish code ret full f) (by unfold drain; omega)
    obtain ⟨t,m,scan,bound,words,two,ready,act⟩ := priced_row code start f d r bill
    change m + reserve t ≤ 6015 + reserve s at bound
    unfold rank at le
    have pos : fuel-1 < fuel := by omega
    rcases act with ⟨here,inc⟩|⟨here,same,pair⟩
    · exact FixedBatch.Slot.Run.pre ((SavedWords.of_mem mem).trans words) (front.trans scan)
        (ih _ pos here two ready (by unfold rank; omega)) (by unfold drain; omega)
    have fillEq := FixedBatch.Slot.fill_step room
    refine FixedBatch.Slot.Run.pre ((SavedWords.of_mem mem).trans words) (front.trans scan)
      (slot_request code here two pair room (drain (fuel-1) 7183 (z.k+1) (reserve t) + 1514664305) ?_) (by unfold drain; omega)
    intro ans q out
    obtain ⟨next,live,data,mark⟩ := inserted two ready room out
    rw [← reserve_insert two out]
    exact ih _ pos next live data (by unfold rank; change 2984-step q + (7183-(z.k+1)) ≤ _; omega)

theorem slot_reach (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (h : Before.Initial s ra) (a : Before.Incoming s z) (d : Ready s) :
    FixedBatch.Slot.Run im s ra (1101857280 + (drain 10167 7183 z.k 2097152 + 1514664305)) (21549-z.k) := by
  have price : 21549-z.k = z.three.cap + (7183+(7183-z.k)) := by
    change _ = 7183 + (7183+(7183-z.k))
    have := z.left
    omega
  rw [price]
  refine FixedBatch.Slot.weaken (FixedBatch.Slot.batch_then code pc (h.right a)
    (by change 0x58208 ≤ 0x920c0; decide) (by change 0x58208 ≤ 0x13e438; decide)
    (bound := drain 10167 7183 z.k 2097152 + 1514664305) (cap := 7183+(7183-z.k)) ?_)
    (Nat.add_le_add_right (FixedBatch.Slot.child (g := z.three) rfl z.right z.six z.seven) _) le_rfl
  intro t ys c out
  obtain ⟨here,v,mem⟩ := Before.transfer h a out
  have live := d.right mem
  have hi := reserve_bound live
  exact FixedBatch.Slot.weaken (slot_loop code ret here v live 10167 (by unfold rank; omega))
    (by unfold drain; omega) le_rfl

#print axioms reserve_insert
#print axioms slot_finish
#print axioms slot_loop
#print axioms slot_reach
end Alias29.U2752.HT3.PendingRead
