import HT3LaunchDrain2752
import HT3LaunchGroupDecision2752

/-! Complete an equal-label comparison at frame 64. Reuse the
insertion proof by identifying the unique state at its 25-step cut. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s t u v x z y : MachineState}
  {seed : BitVec 128} {ra sp : Word}

private theorem unique_end {im : Image} {n p q : Nat}
    (a : Steps im s n p t) (b : Steps im s n q u) : t = u := by
  induction a generalizing q with
  | refl => cases b; rfl
  | step hf hs _ ih =>
    cases b with
    | step hf' hs' tail =>
      cases Option.some.inj (hf.symm.trans hf')
      cases Option.some.inj (hs.symm.trans hs')
      exact ih tail

theorem Decision64.insert (d : Decision64 m h s t u v x z) (r : Loaded m h seed ra sp s)
    (same : label x 0x3c5790 = label x 0x3c3030) :
    ∃ f, Runs m h z f 47 194 1 ∧
      LazyJoin m h x z f (addr 64) (addr 32) 0x321030 0x3c3030 0x3c5790 16 := by
  have b := d.before.group
  have a := d.before.pending
  have inputs : EmptyParent x (addr 64) (addr 32) 0x321030 16 :=
    table (j := 64) b.live r b.link (by unfold emptyAt slotOK untouched Fits; decide +kernel)
  have draw : ReturningRight m x (addr 64) 0x3c3030 0x3c5790 := by
    refine ⟨b.pc,b.mode,b.parent,a.step,?_,?_,same,?_,?_,?_,?_,?_⟩
    · rw [b.frame]; exact a.start
    · rw [b.frame]; exact b.start
    · rw [b.frame]; unfold Span; decide
    · rw [b.frame]; unfold Span; decide
    all_goals unfold Span; decide
  obtain ⟨q,f,_,out⟩ := draw.insert inputs (by constructor <;> decide) (by constructor <;> decide) h
  have eq : q = z := unique_end out.matchRun d.steps
  subst q
  exact ⟨f,out.run,out⟩

def upperWrites := (addr 32+24) :: addr 64 :: writes64

structure Rise (m : Mode) (h : Hash) (s x z y : MachineState) : Prop
    extends Seeking m s y upperWrites 32 where
  step : word y (addr 32) 24 = 1
  cursor : word y (addr 32) 28 = 0
  start : word y (addr 64) 0 = 0x321030
  finish : (word y (addr 64) 4).toNat = 0x321050
  record : JoinedRecord y 0x321030 0x3c3030 0x3c5790 (parentAnswer h z) 16
  marks : ∀ q, Retained.Bank q → y.getMem q = z.getMem q
  trace : ∃ f, LazyJoin m h x z f (addr 64) (addr 32) 0x321030 0x3c3030 0x3c5790 16 ∧
    Steps m.image f 21 21 y ∧ AfterZero (addr 32) f y

theorem Decision64.rise (d : Decision64 m h s t u v x z) (r : Loaded m h seed ra sp s)
    (same : label x 0x3c5790 = label x 0x3c3030) :
    ∃ y, Runs m h z y 68 215 1 ∧ Rise m h s x z y := by
  obtain ⟨f,insert,j⟩ := d.insert r same
  have heap : LiveHeap s f (addr 64 :: writes64) := d.before.group.live.join j (by decide)
  obtain ⟨_,_,_,_,i,b,installed,mem⟩ := heap.installed r (by unfold writes64; decide)
  have fresh : word f (addr 32) 24 = 0 :=
    (live_word mem 32 24 (by decide) (by unfold untouched writes64; decide)).trans
      (congrArg (BitVec.zeroExtend 64) (installed.readback 32 (by decide) (by decide)).step)
  have start : word f (f.getReg .x4) 0 = 0x321030 := by
    rw [← first_eq]; exact j.update.start
  have code : Shared m.image (seek m) := Or.inl (seek_code m)
  obtain ⟨y,run,pc,back⟩ := code.zero_draw j.pc j.mode j.parent fresh
    (by rw [j.frame]; unfold Span; decide) (by unfold Span; decide)
    (by rw [j.frame]; unfold Span; decide) (by rw [start]; unfold Span; decide)
  refine ⟨y,LeafAll.join insert (LeafAll.steps run),
    ⟨pc,back.frame,back.mode,by unfold upperWrites writes64; decide,
      heap.zero back (by constructor <;> decide)⟩,back.step,back.cursor,?_,?_,
    j.update.record.move ?_,?_,f,j,run,back⟩
  · rw [j.frame] at start
    rw [word,back.keep _ (by decide)]; exact start
  · have finish := j.update.finish
    rw [TopHash.slot,j.frame] at finish
    rw [word,back.keep _ (by decide)]; exact finish
  · intro q hq
    exact back.keep q (by rintro rfl; exact absurd hq (by decide))
  · intro q bank
    have lo := bank.1
    exact (back.keep q (by rintro rfl; exact absurd lo (by decide))).trans
      (j.update.keep q (by rw [j.pair.frame]; rintro rfl; exact absurd lo (by decide))
        (.inr (le_trans (by decide) lo)) (.inr (le_trans (by decide) lo)))

/-- The next group starts at frame 520. Its pending left record
is the one inserted at frame 64 on the same run. -/
structure NextGroup (m : Mode) (h : Hash) (s x z y : MachineState) : Prop
    extends Seeking m s y upperWrites 520 where
  pending : Waiting y 32 0x321030 (label y 0x321030)
  record : JoinedRecord y 0x321030 0x3c3030 0x3c5790 (parentAnswer h z) 16
  marks : ∀ q, Retained.Bank q → y.getMem q = z.getMem q
  trace : ∃ p a b c, Runs m h z p 68 215 1 ∧ Rise m h s x z p ∧
    Steps m.image p 18 18 a ∧ Seeking m s a upperWrites 65 ∧
    Steps m.image a 18 18 b ∧ Seeking m s b upperWrites 130 ∧
    Steps m.image b 18 18 c ∧ Seeking m s c upperWrites 260 ∧
    Steps m.image c 18 18 y ∧ Kept p y

theorem Decision64.next (d : Decision64 m h s t u v x z) (r : Loaded m h seed ra sp s)
    (same : label x 0x3c5790 = label x 0x3c3030) :
    ∃ y, Runs m h z y 140 287 1 ∧ NextGroup m h s x z y := by
  obtain ⟨p,up,rise⟩ := d.rise r same
  obtain ⟨a,one,right,ka⟩ := rise.toSeeking.down r
    (by unfold openRow untouched upperWrites writes64; decide +kernel)
    (side := 1) (by decide) rise.step rise.cursor
  obtain ⟨b,two,left,kb⟩ := right.left r
    (by unfold openRow untouched upperWrites writes64; decide +kernel)
    (by unfold untouched upperWrites writes64; decide)
  obtain ⟨c,three,child,kc⟩ := left.left r
    (by unfold openRow untouched upperWrites writes64; decide +kernel)
    (by unfold untouched upperWrites writes64; decide)
  obtain ⟨y,four,tip,ky⟩ := child.left r
    (by unfold openRow untouched upperWrites writes64; decide +kernel)
    (by unfold untouched upperWrites writes64; decide)
  have kept := ((ka.trans kb).trans kc).trans ky
  have read (q : Word) : y.getMem q = p.getMem q := congrFun kept.mem q
  have steps := ((one.trans two).trans three).trans four
  refine ⟨y,LeafAll.join up (LeafAll.steps steps),tip,
    ⟨?_,?_,rfl,by unfold slotOK; decide⟩,rise.record.move (fun q _ => read q),
    fun q hq => (read q).trans (rise.marks q hq),p,a,b,c,up,rise,one,right,two,left,three,child,
    four,kept⟩
  · rw [word,read]; exact rise.step
  · rw [word,read]; exact rise.start

#print axioms Decision64.next
#print axioms Decision64.insert
#print axioms Decision64.rise
end Alias29.U2752.HT3.Launch.Group
