import SignLogHT3RecordRun2752
import SignLogHT3RecordRow2752
import SignLogHT3SlotPending2752

/-! See docs/reduction/SignLogHT3RecordPending2752.md. Adapted from SignLogHT3SlotPending2752. -/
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

open SignerLog.HT3Walk.Bank (Sound Band upper)
variable {entry : MachineState}

private theorem band2 (z : Counts) : Band 2 z.two :=
  ⟨by decide,by decide,rfl,rfl,by change _ ≤ 0xc0000; decide,
    by change 0x1303c0+4*7183 ≤ _; decide,by change _ ≤ 0x1d3d70; decide,by change _ ≤ 0x1ee110; decide⟩

private theorem band3 (z : Counts) : Band 3 z.three :=
  ⟨by decide,by decide,rfl,rfl,by change _ ≤ 0x13e438; decide,
    by change 0x1ae7f8+4*7183 ≤ _; decide,by change _ ≤ 0x2084b0; decide,by change _ ≤ 0x222850; decide⟩

theorem record_finish (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (v : AtTwo s ra z n) (bank : Sound entry s 2) :
    FixedBatch.Checked.Run entry im s ra 1514664305 (7183 + (7183-z.k)) := by
  have h := v.headers.left v.control v.pending v.frame (by rw [v.mode]; decide)
  have ctx : Last.Context s z.two ra 0x1ae7f8 n :=
    ⟨rfl,le_rfl,v.control.root,v.control.link,v.headers.root,v.headers.out3,v.used,
      show 0x1373fc ≤ 0x1ae7f8 by decide,v.right⟩
  intro hash
  obtain ⟨t,x,c,r,hit,le,path⟩ := FixedBatch.Checked.last code ret pc h ctx bank (band2 z) rfl rfl v.size hash
  refine ⟨t,x,c,⟨r.pc,r.status,r.nodes,r.blocks.trans (Nat.le_add_right 7183 _),r.calls,r.price⟩,
    hit,?_,path⟩
  have left := FixedBatch.Slot.child (g := z.two) rfl z.left z.four z.five
  have root : Last.rootCost z.two.cap n ≤ 412807025 := by
    have := v.size
    change (8*n+6)*7183+15 ≤ _
    omega
  omega

theorem record_request (code : Matched.Blocks im b) (pc : s.pc = loc b 240)
    (v : AtTwo s ra z n) (pair : PairReady s) (room : z.k < 7183) (limit : Nat)
    (next : ∀ (a : BitVec 256) t, Matched.Inserted b s t a z.k 524288 →
      FixedBatch.Checked.Run entry im t ra limit (7183+(7183-(z.k+1)))) :
    FixedBatch.Checked.Run entry im s ra (14+(7*z.k+37+limit)) (7183+(7183-z.k)) := by
  have eq : 7183+(7183-z.k) = 1 + (7183+(7183-(z.k+1))) := by omega
  rw [eq]
  exact FixedBatch.Checked.request_table code pc (table v).1 pair
    limit _ next

theorem record_loop (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 141) (v : AtTwo s ra z n) (a : Ready s) (fuel : Nat)
    (le : rank s z ≤ fuel) (bank : Sound entry s 2) : FixedBatch.Checked.Run entry im s ra (drain fuel 7183 z.k (reserve s) + 1514664305) (7183+(7183-z.k)) := by
  induction fuel using Nat.strong_induction_on generalizing s z with
  | h fuel ih =>
    by_cases closed : Before.Closed s z
    · obtain ⟨t,st,here,two,keep⟩ := Before.seek v code pc closed
      have : Before.dispatch z ≤ 25 := by unfold Before.dispatch; split <;> decide
      exact FixedBatch.Checked.Run.pre st (record_finish code ret here two (bank.kept keep)) (by unfold drain; omega)
    obtain ⟨lt,room⟩ := need a closed
    obtain ⟨u,k,front,short,mem,f,d,eq,dest⟩ := record_prepare code pc v a closed (bank.grid 2 (by decide) le_rfl (by decide))
    have good := bank.kept mem
    rcases dest with full|⟨start,r,idx,bill⟩
    · exact FixedBatch.Checked.Run.pre front (record_finish code ret full f good) (by unfold drain; omega)
    obtain ⟨t,m,scan,bound,post,two,ready,act⟩ := record_row code start f d r bill good idx
    change m + reserve t ≤ 6015 + reserve s at bound
    unfold rank at le
    have pos : fuel-1 < fuel := by omega
    rcases act with ⟨here,inc⟩|⟨here,same,pair⟩
    · exact FixedBatch.Checked.Run.pre (front.trans scan)
        (ih _ pos here two ready (by unfold rank; omega) post.1) (by unfold drain; omega)
    have fillEq := FixedBatch.Slot.fill_step room
    refine FixedBatch.Checked.Run.pre (front.trans scan)
      (record_request code here two pair room (drain (fuel-1) 7183 (z.k+1) (reserve t) + 1514664305) ?_) (by unfold drain; omega)
    intro ans q out
    obtain ⟨next,live,data,mark⟩ := inserted two ready room out
    rw [← reserve_insert two out]
    have space : (slot t).toNat+32 ≤ upper 2 := by
      rw [(table two).2.2,w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      change _ ≤ 0x13e438
      omega
    have bank' := post.1.inserted le_rfl (by decide) two.frame (table two).1 space out (post.2 here)
    exact ih _ pos next live data (by unfold rank; change 2984-step q + (7183-(z.k+1)) ≤ _; omega) bank'

theorem record_reach (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (h : Before.Initial s ra) (a : Before.Incoming s z) (d : Ready s) (bank : Sound entry s 3) :
    FixedBatch.Checked.Run entry im s ra (1101857280 + (drain 10167 7183 z.k 2097152 + 1514664305)) (21549-z.k) := by
  have price : 21549-z.k = z.three.cap + (7183+(7183-z.k)) := by
    change _ = 7183 + (7183+(7183-z.k))
    have := z.left
    omega
  rw [price]
  refine FixedBatch.Checked.weaken (FixedBatch.Checked.batch_then code pc (h.right a)
    bank (band3 z)
    (bound := drain 10167 7183 z.k 2097152 + 1514664305) (cap := 7183+(7183-z.k)) ?_)
    (Nat.add_le_add_right (FixedBatch.Slot.child (g := z.three) rfl z.right z.six z.seven) _) le_rfl
  intro t ys c out after
  obtain ⟨here,v,mem⟩ := Before.transfer h a out
  have live := d.right mem
  have hi := reserve_bound live
  exact FixedBatch.Checked.weaken (record_loop code ret here v live 10167 (by unfold rank; omega) after)
    (by unfold drain; omega) le_rfl

#print axioms record_finish
#print axioms record_loop
#print axioms record_reach
end Alias29.U2752.HT3.PendingRead
