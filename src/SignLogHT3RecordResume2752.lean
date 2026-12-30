import SignLogHT3RecordPending2752
import SignLogHT3SlotResume2752

/-! See docs/reduction/SignLogHT3RecordResume2752.md. Adapted from SignLogHT3SlotResume2752. -/
namespace Alias29.U2752.HT3.Resume
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read w small read_congr)
open TopCombine (loc)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1400000

open Grandchild (AtThree Installed)
variable {s t u : MachineState} {im : Image} {b ra : Word}
variable {l : Level} {n i limit cap : Nat}

open SignerLog.HT3Walk.Bank (Sound Band upper)
variable {entry : MachineState}

private theorem band4 (z : Grandchild.Sizes) : Band 4 z.layout :=
  ⟨by decide,by decide,rfl,rfl,by change _ ≤ 0x1bc870; decide,
    by change 0x1d3d70+4*1492 ≤ _; decide,by change _ ≤ 0x22deb0; decide,by change _ ≤ 0x237768; decide⟩

private theorem band5 (z : FrameFive.Sizes) : Band 5 z.layout :=
  ⟨by decide,by decide,rfl,rfl,by change _ ≤ 0x1d6c10; decide,
    by change 0x1ee110+4*1492 ≤ _; decide,by change _ ≤ 0x241020; decide,by change _ ≤ 0x24a8d8; decide⟩

theorem record_loop (code : Matched.Blocks im b) (pc : s.pc = loc b 141)
    (v : Active l s ra n) (fuel : Nat) (le : rank l s n ≤ fuel)
    (bank : Sound entry s l.node)
    (rest : ∀ t m, t.pc = loc b 300 → Active l t ra m → Kept l s t → Sound entry t l.node → FixedBatch.Checked.Run entry im t ra limit cap) :
    FixedBatch.Checked.Run entry im s ra (FixedBatch.Slot.drain fuel l.cap n (reserve l s) + limit) (l.cap-n + cap) := by
  induction fuel using Nat.strong_induction_on generalizing s n with
  | h fuel ih =>
    obtain ⟨u,k,front,short,keep,frame,dest⟩ := record_prepare code pc v
      (bank.grid _ (by cases l <;> decide) le_rfl (by cases l <;> decide))
    have good := bank.kept keep
    have a := v.move keep frame
    have prior : Kept l s u := .of_seek keep frame
    rcases dest with full|⟨start,r,room,idx,bill⟩
    · exact FixedBatch.Checked.Run.pre front (FixedBatch.Checked.weaken (rest u n full a prior good) le_rfl (Nat.le_add_left _ _))
        (by unfold FixedBatch.Slot.drain; omega)
    obtain ⟨t,j,scan,bound,post,change⟩ := record_row code start a r bill good idx
    change j + reserve l t ≤ 6015 + reserve l s at bound
    have history := prior.trans change.kept
    have eq : step l u = step l s := read_congr keep.mem _
    have lt := r.bound
    unfold rank at le
    have pos : fuel-1 < fuel := by omega
    rcases change.act with ⟨here,inc⟩|⟨here,same,pair⟩
    · have next := ih _ pos here change.next (by unfold rank; omega) post.1
        (fun q m pc' data kept => rest q m pc' data (history.trans kept))
      exact FixedBatch.Checked.Run.pre (front.trans scan) next (by unfold FixedBatch.Slot.drain; omega)
    have cost : l.cap-n + cap = 1 + (l.cap-(n+1) + cap) := by omega
    rw [cost]
    have fillEq := FixedBatch.Slot.fill_step room
    refine FixedBatch.Checked.Run.pre (front.trans scan)
      (FixedBatch.Checked.request_table code here change.next.table.1 pair
        (FixedBatch.Slot.drain (fuel-1) l.cap (n+1) (reserve l t)+limit) _ ?_) (by unfold FixedBatch.Slot.drain; omega)
    intro ans q out
    obtain ⟨next,stable,active,mark⟩ := inserted change.next room out
    rw [← reserve_insert change.next room out]
    have space : (TopHash.slot t).toNat+32 ≤ upper l.node := by
      rw [change.next.table.2.2,w,BitVec.toNat_ofNat]
      cases l <;> simp only [Level.cap,Level.start,Level.node,upper,
        SignerLog.HT3Walk.Bank.lower] at room ⊢ <;> split_ifs <;>
        rw [Nat.mod_eq_of_lt (by omega)] <;> omega
    have bank' := post.1.inserted (by cases l <;> decide) (by cases l <;> decide)
      (by rw [change.next.frame]; cases l <;> rfl) change.next.table.1 space out (post.2 here)
    exact ih _ pos next active (by unfold rank; omega) bank'
      (fun w m pc' data kept => rest w m pc' data ((history.trans stable).trans kept))

theorem record_drain (code : Matched.Blocks im b) (pc : s.pc = loc b 141)
    (v : Active l s ra n)
    (bank : Sound entry s l.node)
    (rest : ∀ t m, t.pc = loc b 300 → Active l t ra m → Kept l s t → Sound entry t l.node → FixedBatch.Checked.Run entry im t ra limit cap) :
    FixedBatch.Checked.Run entry im s ra (FixedBatch.Slot.drain (2984+l.cap) l.cap n 2097152 + limit)
      (l.cap-n+cap) := by
  have hi := reserve_bound v.data
  exact FixedBatch.Checked.weaken (record_loop code pc v (2984+l.cap) (by unfold rank; omega) bank rest)
    (by unfold FixedBatch.Slot.drain; omega) le_rfl

variable {z : Grandchild.Sizes}

theorem record_three (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 141) (a : AtThree s ra z n) (ready : Ready .three s) (bank : Sound entry s 3) :
    FixedBatch.Checked.Run entry im s ra (threePrice z.k z.r) (7183-z.r + (21549-z.k)) := by
  have h := a.initial.staticWords
  have active : Active .three s ra z.r :=
    ⟨a.initial.control,a.frame,a.mode,⟨h.start3,a.limit,h.kids3,h.parent3,h.modulus⟩,
      a.earlier.count3,z.three,ready⟩
  unfold threePrice
  refine record_drain (cap := 21549-z.k) (limit := (twoPrice z.k)) code pc active bank ?_
  intro t i here v e after
  have d := incoming e a.input v
  have run := PendingRead.record_reach code ret here (e.initial a.initial) d (e.two a.ready) after
  exact run

theorem record_batch4 (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (p : Installed s ra) (v : Grandchild.Input s z) (a : Ready .three s) (bank : Sound entry s 4) :
    FixedBatch.Checked.Run entry im s ra (fourPrice z.k z.r) (blocks4 z) := by
  obtain ⟨init,before,heap,same⟩ := p.previous
  refine FixedBatch.Checked.weaken (FixedBatch.Checked.batch_then code pc (v.batch p.initial (Grandchild.header heap same))
    bank (band4 z)
    (bound := (threePrice z.k z.r)) (cap := (7183-z.r) + (21549-z.k)) ?_)
    (Nat.add_le_add_right (FixedBatch.Slot.small_child (g := z.layout) rfl z.four z.rows8 z.rows9) (threePrice z.k z.r)) le_rfl
  intro t ys c out after
  obtain ⟨here,q,mem⟩ := Grandchild.transfer heap same p.initial v out
  have ok : ∀ i ∈ watched .three, 0x92000 ≤ i ∧ i%4=0 ∧ i < 0x92200 ∧
      i ≠ 0x92104 ∧ i ≠ 0x9212c ∧ i ≠ 0x92134 := by decide
  exact record_three code ret here q (a.keep (fun i h => mem.field _ (ok i h))) after

theorem record_four (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 141) (p : Installed s ra) (v : Grandchild.Input s z)
    (mode : s.getReg .x7 = 1) (lim : read s 0x92108 = 0x1c82f0)
    (a : Ready .four s) (d : Ready .three s) (bank : Sound entry s 4) :
    FixedBatch.Checked.Run entry im s ra (pendingPrice z.k z.r z.old4) (1492-z.old4 + blocks4 z) := by
  obtain ⟨_,_,heap,same⟩ := p.previous
  have h := Grandchild.header heap same
  have active : Active .four s ra z.old4 :=
    ⟨p.initial.control,v.frame,mode,⟨h.start,lim,h.kids,h.parent,h.modulus⟩,v.count,z.four,a⟩
  unfold pendingPrice
  refine record_drain (cap := blocks4 z) (limit := (fourPrice z.k z.r)) code pc active bank ?_
  intro t m here live e after
  have ok : ∀ q ∈ watched .three, Away .four q := by decide
  exact record_batch4 (z := raised z m live.bound) code ret here (e.installed p) (input e v live)
    (d.keep (fun q h => e.mem _ (ok q h))) after

#print axioms record_loop
#print axioms record_three
#print axioms record_four
end Alias29.U2752.HT3.Resume

namespace Alias29.U2752.HT3.Resume
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read w small read_congr)
open TopCombine (loc)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1400000

open SignerLog.HT3Walk.Bank (Sound)
variable {entry : MachineState}
open Grandchild (Installed)
open PendingRead (FinalCost)
open Keygen.RootPackets (Pair)
open Alias29.Images.Pk (root)
open OracleComp
variable {s : MachineState} {im : Image} {b ra : Word} {z : FrameFive.Sizes}

theorem record_reach (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (p : Installed s ra) (h : FrameFive.Header s)
    (v : FrameFive.Input s z) (a : Ready .four s) (d : Ready .three s) (bank : Sound entry s 5) :
    FixedBatch.Checked.Run entry im s ra (fivePrice z.k z.r z.old4) (blocks z) := by
  have price : blocks z = z.layout.cap + (1492-z.old4 + blocks4 (z.next 0 (by decide))) := by
    change _ = 1492 + (1492-z.old4 + (1492 + ((7183-z.r) + (21549-z.k))))
    have := z.two
    unfold blocks
    omega
  rw [price]
  refine FixedBatch.Checked.weaken (FixedBatch.Checked.batch_then code pc (v.batch p h)
    bank (band5 z)
    (bound := (pendingPrice z.k z.r z.old4)) (cap := 1492-z.old4 + blocks4 (z.next 0 (by decide))) ?_)
    (Nat.add_le_add_right (FixedBatch.Slot.small_child (g := z.layout) rfl z.five z.rows10 z.rows11)
      (pendingPrice z.k z.r z.old4)) le_rfl
  intro t ys c out after
  obtain ⟨here,m⟩ := FrameFive.transfer p out
  have safe : ∀ l : Level, ∀ q ∈ watched l, FrameFive.Outside q := by
    intro l; cases l <;> decide
  exact record_four (z := z.next _ m.count) code ret here (m.mem.installed p m.regs)
    (m.input v) m.mode ((m.mem _ (by decide)).trans h.limit4)
    (a.keep (fun q hq => m.mem _ (safe _ q hq)))
    (d.keep (fun q hq => m.mem _ (safe _ q hq))) after

#print axioms record_reach
end Alias29.U2752.HT3.Resume
