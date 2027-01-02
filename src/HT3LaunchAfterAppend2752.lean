import HT3LaunchReturn2562752

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits)
open TopSeek
section
open Frames (addr)
open LeafMark (Mode)
variable {m : Mode} {h : Hash} {s t v u w : MachineState}
  {seed : BitVec 128} {ra sp : Word}

structure Pair128 (m : Mode) (s u w : MachineState) : Prop where
  steps : Steps m.image u 25 25 w
  compared : LeftCompared m u w 128 0x48f470 0x48f7f8
  pc : w.pc = loc (seek m) 99
  left : w.getReg .x17 = 0x48f470
  right : w.getReg .x18 = 0x48f7f8
  step : word w (addr 128) 24 = 2
  cursor : word w (addr 128) 28 = 0x48f818
  start : TopHash.start w = 0x3c3030
  slot : TopHash.slot w = 0x3c3050
  parent : TopHash.parent w = addr 64
  header : TopHash.header w = 0x10003200
  ready : TopHash.PairReady w
  table : Matched.Table w 1 16
  live : LiveHeap s w refilledWrites
  marks : ∀ q, Retained.Bank q → w.getMem q = u.getMem q

theorem Return256.up (a : Return256 m h s t v u) (r : Loaded m h seed ra sp s) :
    ∃ w, Pair128 m s u w := by
  obtain ⟨w,steps,c⟩ := a.resume.compare
  have same := a.zero.trans a.waiting.zero.symm
  obtain ⟨_,pc,left,right,step,cursor⟩ := c.outcome.resolve_right (fun miss => miss.1 same)
  have live := c.live a.live (by unfold refilledWrites; decide) (by decide)
  obtain ⟨ref,_,_,ports,x,f,heap,mem⟩ := live.installed r (by unfold refilledWrites; decide)
  have frame := c.frame
  have node := heap.readback 128 (by decide) (by decide)
  have parent : TopHash.parent w = addr 64 := by
    rw [TopHash.parent,frame]
    exact (live_word mem 128 20 (by decide) (by unfold untouched refilledWrites; decide)).trans
      (congrArg (BitVec.zeroExtend 64) node.parent)
  have start : TopHash.start w = 0x3c3030 := by
    rw [TopHash.start,frame,c.keep _ (by decide)]; exact a.waiting.start
  have slot : TopHash.slot w = 0x3c3050 := by
    apply BitVec.eq_of_toNat_eq
    rw [TopHash.slot,frame,c.keep _ (by decide)]; exact a.waiting.finish
  have span : TopHash.Span (w.getReg .x4) 64 := by rw [frame]; constructor <;> decide
  refine ⟨w,steps,c,pc,left,right,step,cursor,start,slot,parent,?_,
    ⟨ports,?_,span,?_,?_⟩,⟨⟨span,?_,?_,?_,?_⟩,?_,?_,?_,by unfold Fits; decide,?_⟩,live,?_⟩
  · rw [TopHash.header,frame,mem _ (by unfold untouched refilledWrites; decide)]
    exact node.header
  · rw [frame,ref]; decide
  · rw [left]; constructor <;> decide
  · rw [right]; constructor <;> decide
  · rw [parent]; constructor <;> decide
  · rw [slot]; constructor <;> decide
  · rw [frame,slot]; decide
  · rw [parent,slot]; decide
  · rw [frame,start]; decide
  · rw [start]; decide
  · rw [start,slot]; decide
  · rw [TopHash.modulus,parent]
    exact (live_word mem 64 12 (by decide) (by unfold untouched refilledWrites; decide)).trans
      (congrArg (BitVec.zeroExtend 64) (heap.readback 64 (by decide) (by decide)).modulus)
  · intro q bank
    exact c.keep q (by rintro rfl; exact absurd bank.1 (by decide))

theorem Pair128.payload (b : Pair128 m s u w) (a : Return256 m h s t v u) :
    w.getMem 0x48f470 = (parentAnswer h t).extractLsb' 0 64 ∧
      w.getMem 0x48f478 = TopHash.high (parentAnswer h t) := by
  rw [b.compared.keep _ (by decide),b.compared.keep _ (by decide)]
  exact ⟨a.record.1,a.record.2.1⟩
end
section
open LeafMark (Mode Runs)
variable {m : Mode} {h : Hash} {s x z t w : MachineState}
  {seed : BitVec 128} {ra sp : Word} {i k : Nat}

theorem layout520 : tipAt upperWrites 520 0x4bc690 := by
  unfold tipAt emptyAt slotOK Fits untouched
  decide +kernel

structure AfterAppend (m : Mode) (h : Hash) (s x z t w : MachineState) (i k : Nat) : Prop where
  source : AfterRefill m h s x z t i
  run : Runs m h z w k (k+294) 2
  marks : ∀ q, Retained.Bank q → w.getMem q = z.getMem q
  outcome :
    (label x 0x3c5790 ≠ label x 0x3c3030 ∧ ∃ v u, k = i + (43 + scanSteps v 1) + 25 ∧
      Return256 m h s t v u ∧ Pair128 m s u w) ∨
    (label x 0x3c5790 = label x 0x3c3030 ∧ k = 212 ∧
      NextGroup m h s x z t ∧ Runs m h t w 72 219 1 ∧
      Tip m h s t w upperWrites 520 0x4bc690 ∧
      Waiting w 32 0x321030 (label t 0x321030))

theorem AfterRefill.append (a : AfterRefill m h s x z t i) (r : Loaded m h seed ra sp s) :
    ∃ w k, AfterAppend m h s x z t w i k := by
  rcases a.outcome with ⟨miss,_,pair,y,_,_,_,b⟩ | ⟨hit,eq,next⟩
  · obtain ⟨v,u,ret⟩ := b.append pair a.source
    obtain ⟨w,above⟩ := ret.up r
    have run := LeafAll.join (LeafAll.join a.run ret.append.run) (LeafAll.steps above.steps)
    refine ⟨w,_,a,LeafAll.price_eq run rfl (by omega) rfl,?_,.inl ⟨miss,v,u,rfl,ret,above⟩⟩
    intro q bank
    exact (above.marks q bank).trans ((ret.marks q bank).trans (a.marks q bank))
  · obtain ⟨w,run,tip⟩ := run_tip next.toSeeking r layout520
    have keep := next.pending.move tip.preserved (by
      intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl <;> decide)
    subst i
    exact ⟨w,212,a,LeafAll.join a.run run,
      fun q bank => (tip.preserved.marks q bank).trans (a.marks q bank),
      .inr ⟨hit,rfl,next,run,tip,keep⟩⟩

theorem AfterAppend.cost (a : AfterAppend m h s x z t w i k) :
    k = 212 ∨ k = 293 ∨ k = 295 ∨ k = 296 ∨ k = 297 ∨ k = 298 ∨ k = 299 := by
  rcases a.outcome with ⟨miss,v,_,eq,b,_⟩ | ⟨_,eq,_⟩
  · obtain ⟨_,_,_,_,_,first,_,c⟩ := a.source.outcome.resolve_right (fun hit => miss hit.1)
    have one := c.source.price
    have two := b.append.cost
    omega
  · exact .inl eq
end
#print axioms layout520
#print axioms AfterRefill.append
#print axioms AfterAppend.cost
end Alias29.U2752.HT3.Launch.Group
