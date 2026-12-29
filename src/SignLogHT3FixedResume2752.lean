import SignLogHT3FixedPending2752
import HT3ResumeKeygen2752

/-! See docs/reduction/SignLogHT3FixedResume2752.md. Adapted from HT3ResumeLoop2752,
HT3ResumeThree2752, HT3ResumeFour2752 and HT3ResumeKeygen2752. -/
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

theorem fixed_loop (code : Matched.Blocks im b) (pc : s.pc = loc b 141)
    (v : Active l s ra n) (fuel : Nat) (le : rank l s n ≤ fuel)
    (rest : ∀ t m, t.pc = loc b 300 → Active l t ra m → Kept l s t → FixedBatch.Run im t ra limit cap) :
    FixedBatch.Run im s ra (budget fuel + limit) (l.cap-n + cap) := by
  induction fuel using Nat.strong_induction_on generalizing s n with
  | h fuel ih =>
    obtain ⟨u,k,front,short,keep,frame,dest⟩ := prepare code pc v
    have a := v.move keep frame
    have prior : Kept l s u := .of_seek keep frame
    rcases dest with full|⟨start,r,room⟩
    · exact FixedBatch.Run.pre front (FixedBatch.weaken (rest u n full a prior) le_rfl (Nat.le_add_left _ _))
        (by unfold budget; omega)
    obtain ⟨t,j,scan,bound,change⟩ := row code start a r
    have history := prior.trans change.kept
    have eq : step l u = step l s := read_congr keep.mem _
    have lt := r.bound
    unfold rank at le
    have pos : fuel-1 < fuel := by omega
    rcases change.act with ⟨here,inc⟩|⟨here,same,pair⟩
    · have next := ih _ pos here change.next (by unfold rank; omega)
        (fun q m pc' data kept => rest q m pc' data (history.trans kept))
      exact FixedBatch.Run.pre (front.trans scan) next (by unfold budget; omega)
    have cost : l.cap-n + cap = 1 + (l.cap-(n+1) + cap) := by omega
    rw [cost]
    have hi : n ≤ 7183 := room.le.trans (by cases l <;> decide)
    refine FixedBatch.Run.pre (front.trans scan)
      (FixedBatch.request_table code here change.next.table.1 pair hi
        (budget (fuel-1)+limit) _ ?_) (by unfold budget; omega)
    intro ans q out
    obtain ⟨next,stable,active,mark⟩ := inserted change.next room out
    exact ih _ pos next active (by unfold rank; omega)
      (fun w m pc' data kept => rest w m pc' data ((history.trans stable).trans kept))

theorem fixed_drain (code : Matched.Blocks im b) (pc : s.pc = loc b 141)
    (v : Active l s ra n)
    (rest : ∀ t m, t.pc = loc b 300 → Active l t ra m → Kept l s t → FixedBatch.Run im t ra limit cap) :
    FixedBatch.Run im s ra (budget (2984+l.cap)+limit) (l.cap-n+cap) :=
  fixed_loop code pc v _ (by unfold rank; omega) rest

variable {z : Grandchild.Sizes}

theorem fixed_three (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 141) (a : AtThree s ra z n) (ready : Ready .three s) :
    FixedBatch.Run im s ra (budget (2984+7183) + after3 z) (7183-z.r + (21549-z.k)) := by
  have h := a.initial.staticWords
  have active : Active .three s ra z.r :=
    ⟨a.initial.control,a.frame,a.mode,⟨h.start3,a.limit,h.kids3,h.parent3,h.modulus⟩,
      a.earlier.count3,z.three,ready⟩
  refine fixed_drain code pc active ?_
  intro t i here v e
  have d := incoming e a.input v
  have run := PendingRead.fixed_reach code ret here (e.initial a.initial) d (e.two a.ready)
  exact FixedBatch.weaken run (Nat.add_le_add_right
    (full_limit (refreshed (z.pack n a.count) i v.bound).three v.bound) _) le_rfl

theorem fixed_batch4 (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (p : Installed s ra) (v : Grandchild.Input s z) (a : Ready .three s) :
    FixedBatch.Run im s ra (after4 z) (blocks4 z) := by
  obtain ⟨init,before,heap,same⟩ := p.previous
  refine FixedBatch.weaken (FixedBatch.Run.batch_then code pc (v.batch p.initial (Grandchild.header heap same))
    (bound := budget (2984+7183)+after3 z) (cap := (7183-z.r) + (21549-z.k)) ?_)
    (Nat.add_le_add_right (full_limit z.layout z.four) _) le_rfl
  intro t ys c out
  obtain ⟨here,q,mem⟩ := Grandchild.transfer heap same p.initial v out
  have ok : ∀ i ∈ watched .three, 0x92000 ≤ i ∧ i%4=0 ∧ i < 0x92200 ∧
      i ≠ 0x92104 ∧ i ≠ 0x9212c ∧ i ≠ 0x92134 := by decide
  exact fixed_three code ret here q (a.keep (fun i h => mem.field _ (ok i h)))

theorem fixed_four (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 141) (p : Installed s ra) (v : Grandchild.Input s z)
    (mode : s.getReg .x7 = 1) (lim : read s 0x92108 = 0x1c82f0)
    (a : Ready .four s) (d : Ready .three s) :
    FixedBatch.Run im s ra (budget (2984+1492)+after4 z) (1492-z.old4 + blocks4 z) := by
  obtain ⟨_,_,heap,same⟩ := p.previous
  have h := Grandchild.header heap same
  have active : Active .four s ra z.old4 :=
    ⟨p.initial.control,v.frame,mode,⟨h.start,lim,h.kids,h.parent,h.modulus⟩,v.count,z.four,a⟩
  refine fixed_drain code pc active ?_
  intro t m here live e
  have ok : ∀ q ∈ watched .three, Away .four q := by decide
  exact fixed_batch4 (z := raised z m live.bound) code ret here (e.installed p) (input e v live)
    (d.keep (fun q h => e.mem _ (ok q h)))

#print axioms fixed_loop
#print axioms fixed_three
#print axioms fixed_four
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

theorem fixed_reach (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (pc : s.pc = loc b 300) (p : Installed s ra) (h : FrameFive.Header s)
    (v : FrameFive.Input s z) (a : Ready .four s) (d : Ready .three s) :
    FixedBatch.Run im s ra (limit z) (blocks z) := by
  have price : blocks z = z.layout.cap + (1492-z.old4 + blocks4 (z.next 0 (by decide))) := by
    change _ = 1492 + (1492-z.old4 + (1492 + ((7183-z.r) + (21549-z.k))))
    have := z.two
    unfold blocks
    omega
  rw [price]
  refine FixedBatch.Run.batch_then code pc (v.batch p h) ?_
  intro t ys c out
  obtain ⟨here,m⟩ := FrameFive.transfer p out
  have safe : ∀ l : Level, ∀ q ∈ watched l, FrameFive.Outside q := by
    intro l; cases l <;> decide
  exact fixed_four (z := z.next _ m.count) code ret here (m.mem.installed p m.regs)
    (m.input v) m.mode ((m.mem _ (by decide)).trans h.limit4)
    (a.keep (fun q hq => m.mem _ (safe _ q hq)))
    (d.keep (fun q hq => m.mem _ (safe _ q hq)))

#print axioms fixed_reach
end Alias29.U2752.HT3.Resume
