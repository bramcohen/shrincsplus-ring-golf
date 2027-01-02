import HT3RouteMarksState
import HT3LaunchRouteLoaded2752

/-! The frame writes recorded by the route stop below the two saved
caller words. They start above the complete 412-triple array. -/

namespace Alias29.U2752.HT3.Launch
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer
open LeafMark (Runs)
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {h : Hash} {sk : SecretKey} {s t u v x z y : MachineState}
  {i j k n : Nat}
  {ws : List Word} {m : LeafMark.Mode}

/-- Outside the frame table the live heap still contains the original
triples and saved words. The HASH packet and both mark arrays have
separate preservation conditions. -/
structure LeafFrame (s t : MachineState) : Prop where
  tree : t.getMem 0x2008 = s.getMem 0x2008
  bank : ∀ q, Retained.Bank q → t.getMem q = s.getMem q
  heap : ∀ q : Word, 0x80000 ≤ q.toNat → q.toNat < 0xb2010 →
    q.toNat < 0x92040 ∨ 0x9ee00 ≤ q.toNat → t.getMem q = s.getMem q

theorem LeafFrame.kept (a : LeafFrame s t) : HT3Coeff.Kept s t 412 :=
  ⟨Retained.Kept.of_frame a.bank, fun q lo hi => a.heap q lo (by omega) (.inl (by omega))⟩

theorem LeafFrame.values (a : LeafFrame s t) (d : LeafValues sk h s) :
    LeafValues sk h t :=
  ⟨(a.heap _ (by decide) (by decide) (.inr (by decide))).trans d.index,
    a.tree.trans d.tree, fun f hf => (d.outputs f hf).keep a.kept hf le_rfl⟩

theorem LeafFrame.extend (a : LeafFrame s t) (marks : Retained.Range h u s 0 389340 k)
    (run : Runs .sign h s t i j n) : Retained.Range h u t 0 389340 (k+i) :=
  marks.trans (Retained.skip ⟨j,n,run⟩ marks.bound a.bank)

def FrameStores (ws : List Word) : Prop :=
  ws.all (fun q => decide (0x92040 ≤ q.toNat ∧ q.toNat < 0x9ee00)) = true

theorem LiveHeap.leafFrame (a : LiveHeap s t ws) (whereAt : FrameStores ws)
    (bank : ∀ q, Retained.Bank q → t.getMem q = s.getMem q) : LeafFrame s t := by
  refine ⟨a.tree, bank, fun q lo hi far => a.keep q lo hi ?_⟩
  intro mem
  have mid := of_decide_eq_true ((List.all_eq_true.mp whereAt) q mem)
  omega

namespace Group

/-- The first frame-64 decision and both continuations have write
lists entirely inside the installed table. -/
private theorem locations :
    FrameStores changes516 ∧ FrameStores (groupWrites 129 ++ changes516) ∧
    FrameStores writes64 ∧ FrameStores refillWrites ∧ FrameStores upperWrites := by
  unfold FrameStores
  decide +kernel

theorem Route.leafFrames (a : Route m h s v x z y i j n) :
    LeafFrame s v ∧ LeafFrame s x ∧ LeafFrame s z ∧ LeafFrame s y := by
  obtain ⟨_,_,_,_,four,second,d⟩ := a.history
  obtain ⟨one,two,three,miss,hit⟩ := locations
  have fifth := d.before.seek
  have before : LeafFrame s v := fifth.live.leafFrame one fun q b =>
    (fifth.marks q b).trans ((second.marks q b).trans (four.marks q b))
  have paired := d.before.group
  have atCompare : LeafFrame s x := paired.live.leafFrame two fun q b =>
    (paired.preserved.marks q b).trans (before.bank q b)
  have result : LeafFrame s z := d.live.leafFrame three fun q b =>
    (d.marks q b).trans (before.bank q b)
  have last : ∀ q, Retained.Bank q → y.getMem q = s.getMem q :=
    fun q b => (a.marks q b).trans (result.bank q b)
  refine ⟨before,atCompare,result,?_⟩
  rcases a.outcome with ⟨_,_,_,_,next⟩ | ⟨_,_,_,_,next⟩
  · exact next.live.leafFrame miss last
  · exact next.live.leafFrame hit last

theorem Route.nextSeek (a : Route m h s v x z y i j n) :
    Seeking m s y (if n = 0 then refillWrites else upperWrites) (if n = 0 then 256 else 520) := by
  rcases a.outcome with ⟨_,_,_,rfl,next⟩ | ⟨_,_,_,rfl,next⟩
  · exact next.toSeeking
  · exact next.toSeeking

/-- The next lookup has restored the caller, packet ports and root
pointer. The incoming answer determines whether to retry or advance. -/
structure Exit64 (y : MachineState) (n : Nat) : Prop where
  pc : y.pc = 0x5a3c
  frame : y.getReg .x4 = Frames.addr (if n = 0 then 256 else 520)
  mode : y.getReg .x7 = 0
  stack : y.getReg .x2 = 0x18d0
  control : y.getReg .x3 = 0xb2000
  link : y.getMem 0xb2000 = 0x1010
  root : y.getReg .x6 = 0x92040
  ports : TopHash.Ports y

theorem Route.control (a : Route .sign h s v x z y i j n) (r : First sk h s) :
    Exit64 y n := by
  have next := a.nextSeek
  obtain ⟨root,sp,link,ports,_⟩ := next.live.installed r next.link
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,store,par⟩ := r.trace
  have ctl := (next.live.regs .x3 (by decide)).trans
    ((par.retained _ (by decide)).trans store.snapshot.control)
  exact ⟨next.pc,next.frame,next.mode,sp,ctl,link,root,ports⟩

#print axioms Route.leafFrames
#print axioms Route.nextSeek
#print axioms Route.control
end Group
end Alias29.U2752.HT3.Launch
