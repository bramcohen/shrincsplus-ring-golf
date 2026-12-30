import SignLogHT3SlotPending2752
import HT3ResumeKeygen2752

/-! See docs/reduction/SignLogHT3SlotResume2752.md. Adapted from SignLogHT3FixedResume2752. -/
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

def reserve (l : Level) (s : MachineState) :=
  CursorCost.credit l.kid (step l s) (cur l s) s

theorem reserve_bound (v : Ready l s) : reserve l s ≤ 2097152 :=
  CursorCost.bounded (by have := v.first.2.2; omega) (by have := v.second.2.2; omega)

theorem reserve_insert {a : BitVec 256} (v : Active l s ra n) (room : n < l.cap)
    (out : Matched.Inserted b s t a n l.modulus) : reserve l t = reserve l s := by
  obtain ⟨_,keep,_,ix⟩ := inserted v room out
  have state := out.field v.table.1 24 (by decide) (by decide)
  rw [v.frame] at state
  have ptr : cur l t = cur l s := by
    cases l <;> exact congrArg (fun a => (extractWord32 a 1).toNat) state
  unfold reserve CursorCost.credit
  rw [ix,ptr]
  have same : CursorCost.start l.kid (step l s) t = CursorCost.start l.kid (step l s) s := by
    apply keep.mem
    unfold CursorCost.addr
    split <;> cases l <;> decide
  rw [same]

theorem slot_loop (code : Matched.Blocks im b) (pc : s.pc = loc b 141)
    (v : Active l s ra n) (fuel : Nat) (le : rank l s n ≤ fuel)
    (rest : ∀ t m, t.pc = loc b 300 → Active l t ra m → Kept l s t → FixedBatch.Slot.Run im t ra limit cap) :
    FixedBatch.Slot.Run im s ra (FixedBatch.Slot.drain fuel l.cap n (reserve l s) + limit) (l.cap-n + cap) := by
  induction fuel using Nat.strong_induction_on generalizing s n with
  | h fuel ih =>
    obtain ⟨u,k,front,short,keep,frame,dest⟩ := priced_prepare code pc v
    have a := v.move keep frame
    have prior : Kept l s u := .of_seek keep frame
    rcases dest with full|⟨start,r,room,bill⟩
    · exact FixedBatch.Slot.Run.pre (.of_mem keep.mem) front (FixedBatch.Slot.weaken (rest u n full a prior) le_rfl (Nat.le_add_left _ _))
        (by unfold FixedBatch.Slot.drain; omega)
    obtain ⟨t,j,scan,bound,words,change⟩ := priced_row code start a r bill
    change j + reserve l t ≤ 6015 + reserve l s at bound
    have history := prior.trans change.kept
    have eq : step l u = step l s := read_congr keep.mem _
    have lt := r.bound
    unfold rank at le
    have pos : fuel-1 < fuel := by omega
    rcases change.act with ⟨here,inc⟩|⟨here,same,pair⟩
    · have next := ih _ pos here change.next (by unfold rank; omega)
        (fun q m pc' data kept => rest q m pc' data (history.trans kept))
      exact FixedBatch.Slot.Run.pre ((SavedWords.of_mem keep.mem).trans words) (front.trans scan) next (by unfold FixedBatch.Slot.drain; omega)
    have cost : l.cap-n + cap = 1 + (l.cap-(n+1) + cap) := by omega
    rw [cost]
    have fillEq := FixedBatch.Slot.fill_step room
    refine FixedBatch.Slot.Run.pre ((SavedWords.of_mem keep.mem).trans words) (front.trans scan)
      (FixedBatch.Slot.request_table code here change.next.table.1 pair
        (by rw [change.next.frame]; cases l <;> decide)
        (by rw [change.next.table.2.1]; cases l <;> decide)
        (FixedBatch.Slot.drain (fuel-1) l.cap (n+1) (reserve l t)+limit) _ ?_) (by unfold FixedBatch.Slot.drain; omega)
    intro ans q out
    obtain ⟨next,stable,active,mark⟩ := inserted change.next room out
    rw [← reserve_insert change.next room out]
    exact ih _ pos next active (by unfold rank; omega)
      (fun w m pc' data kept => rest w m pc' data ((history.trans stable).trans kept))

theorem slot_drain (code : Matched.Blocks im b) (pc : s.pc = loc b 141)
    (v : Active l s ra n)
    (rest : ∀ t m, t.pc = loc b 300 → Active l t ra m → Kept l s t → FixedBatch.Slot.Run im t ra limit cap) :
    FixedBatch.Slot.Run im s ra (FixedBatch.Slot.drain (2984+l.cap) l.cap n 2097152 + limit)
      (l.cap-n+cap) := by
  have hi := reserve_bound v.data
  exact FixedBatch.Slot.weaken (slot_loop code pc v (2984+l.cap) (by unfold rank; omega) rest)
    (by unfold FixedBatch.Slot.drain; omega) le_rfl

variable {z : Grandchild.Sizes}

def twoPrice (k : Nat) :=
  1101857280 + (FixedBatch.Slot.drain 10167 7183 k 2097152 + 1514664305)

def threePrice (k r : Nat) :=
  FixedBatch.Slot.drain (2984+Level.three.cap) Level.three.cap r 2097152 + twoPrice k

def fourPrice (k r : Nat) := 49220909 + threePrice k r

def pendingPrice (k r old : Nat) :=
  FixedBatch.Slot.drain (2984+Level.four.cap) Level.four.cap old 2097152 + fourPrice k r

def fivePrice (k r old : Nat) := 49220909 + pendingPrice k r old

theorem slot_three (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 141) (a : AtThree s ra z n) (ready : Ready .three s) :
    FixedBatch.Slot.Run im s ra (threePrice z.k z.r) (7183-z.r + (21549-z.k)) := by
  have h := a.initial.staticWords
  have active : Active .three s ra z.r :=
    ⟨a.initial.control,a.frame,a.mode,⟨h.start3,a.limit,h.kids3,h.parent3,h.modulus⟩,
      a.earlier.count3,z.three,ready⟩
  unfold threePrice
  refine slot_drain (cap := 21549-z.k) (limit := (twoPrice z.k)) code pc active ?_
  intro t i here v e
  have d := incoming e a.input v
  have run := PendingRead.slot_reach code ret here (e.initial a.initial) d (e.two a.ready)
  exact run

theorem slot_batch4 (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (p : Installed s ra) (v : Grandchild.Input s z) (a : Ready .three s) :
    FixedBatch.Slot.Run im s ra (fourPrice z.k z.r) (blocks4 z) := by
  obtain ⟨init,before,heap,same⟩ := p.previous
  refine FixedBatch.Slot.weaken (FixedBatch.Slot.batch_then code pc (v.batch p.initial (Grandchild.header heap same))
    (by change 0x58208 ≤ 0x92100; decide) (by change 0x58208 ≤ 0x1bc870; decide)
    (bound := (threePrice z.k z.r)) (cap := (7183-z.r) + (21549-z.k)) ?_)
    (Nat.add_le_add_right (FixedBatch.Slot.small_child (g := z.layout) rfl z.four z.rows8 z.rows9) (threePrice z.k z.r)) le_rfl
  intro t ys c out
  obtain ⟨here,q,mem⟩ := Grandchild.transfer heap same p.initial v out
  have ok : ∀ i ∈ watched .three, 0x92000 ≤ i ∧ i%4=0 ∧ i < 0x92200 ∧
      i ≠ 0x92104 ∧ i ≠ 0x9212c ∧ i ≠ 0x92134 := by decide
  exact slot_three code ret here q (a.keep (fun i h => mem.field _ (ok i h)))

theorem slot_four (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 141) (p : Installed s ra) (v : Grandchild.Input s z)
    (mode : s.getReg .x7 = 1) (lim : read s 0x92108 = 0x1c82f0)
    (a : Ready .four s) (d : Ready .three s) :
    FixedBatch.Slot.Run im s ra (pendingPrice z.k z.r z.old4) (1492-z.old4 + blocks4 z) := by
  obtain ⟨_,_,heap,same⟩ := p.previous
  have h := Grandchild.header heap same
  have active : Active .four s ra z.old4 :=
    ⟨p.initial.control,v.frame,mode,⟨h.start,lim,h.kids,h.parent,h.modulus⟩,v.count,z.four,a⟩
  unfold pendingPrice
  refine slot_drain (cap := blocks4 z) (limit := (fourPrice z.k z.r)) code pc active ?_
  intro t m here live e
  have ok : ∀ q ∈ watched .three, Away .four q := by decide
  exact slot_batch4 (z := raised z m live.bound) code ret here (e.installed p) (input e v live)
    (d.keep (fun q h => e.mem _ (ok q h)))

#print axioms slot_loop
#print axioms slot_three
#print axioms slot_four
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

open Grandchild (Installed)
open PendingRead (FinalCost)
open Keygen.RootPackets (Pair)
open Alias29.Images.Pk (root)
open OracleComp
variable {s : MachineState} {im : Image} {b ra : Word} {z : FrameFive.Sizes}

theorem slot_reach (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (p : Installed s ra) (h : FrameFive.Header s)
    (v : FrameFive.Input s z) (a : Ready .four s) (d : Ready .three s) :
    FixedBatch.Slot.Run im s ra (fivePrice z.k z.r z.old4) (blocks z) := by
  have price : blocks z = z.layout.cap + (1492-z.old4 + blocks4 (z.next 0 (by decide))) := by
    change _ = 1492 + (1492-z.old4 + (1492 + ((7183-z.r) + (21549-z.k))))
    have := z.two
    unfold blocks
    omega
  rw [price]
  refine FixedBatch.Slot.weaken (FixedBatch.Slot.batch_then code pc (v.batch p h)
    (by change 0x58208 ≤ 0x92140; decide) (by change 0x58208 ≤ 0x1d6c10; decide)
    (bound := (pendingPrice z.k z.r z.old4)) (cap := 1492-z.old4 + blocks4 (z.next 0 (by decide))) ?_)
    (Nat.add_le_add_right (FixedBatch.Slot.small_child (g := z.layout) rfl z.five z.rows10 z.rows11)
      (pendingPrice z.k z.r z.old4)) le_rfl
  intro t ys c out
  obtain ⟨here,m⟩ := FrameFive.transfer p out
  have safe : ∀ l : Level, ∀ q ∈ watched l, FrameFive.Outside q := by
    intro l; cases l <;> decide
  exact slot_four (z := z.next _ m.count) code ret here (m.mem.installed p m.regs)
    (m.input v) m.mode ((m.mem _ (by decide)).trans h.limit4)
    (a.keep (fun q hq => m.mem _ (safe _ q hq)))
    (d.keep (fun q hq => m.mem _ (safe _ q hq)))

#print axioms slot_reach
end Alias29.U2752.HT3.Resume
