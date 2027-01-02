import SignMenuRouteFirst
import SignStoreOwnerExit

/-! The owner and HT0 miss handlers jump to the same instruction.
Retain the owner stage in the history, the consumed digest on tape,
and the caller's projected data through that join. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores
open Stores.Owner (Height)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {A : Word → Prop} {old decoded s t u v : MachineState} {p : Place} {n b : Nat}
  {entry : MachineState} {q : Hash} {mark : Mark} {P : Projection} {st : St}
  {h : Height} {post : MachineState → Prop}

/-- The tip restores x3 and does not touch the saved return link. -/
theorem Stores.Owner.Resumed.control (r : Owner.Resumed h q s t) :
    t.getReg .x3 = 0x100000 ∧ t.getMem 0x100000 = h.link := by
  obtain ⟨w,_,tip,out⟩ := r.visit
  obtain ⟨v,seek,keep⟩ := tip.prior
  have lo := tip.entry.frame_lo
  have start := tip.entry.list_lo
  refine ⟨(out.saved _ (by decide)).trans tip.tip.ctrl,
    Eq.trans ?_ ((congrFun keep.mem _).trans seek.link)⟩
  refine out.frame _ (tip.entry.outside _ (by decide)) ?_ (.inl ?_) ?_
  · change 0x100000 ≠ _; omega
  · change 0x100000 < _; omega
  · intro i eq
    have first := (OwnerTip.search_found eq).1
    change 0x100000 ≠ _
    omega

namespace Attached.Route

/-- The only words required after the owner tree on a miss. The
counter is needed only if a fresh paid slot remains. -/
structure RetryFrame (A : Word → Prop) (b : Nat) (s t : MachineState) : Prop where
  state : t.getReg .x2 = s.getReg .x2
  paid : t.getMem 0x18d8 = s.getMem 0x18d8
  index : 0 < b → t.getMem 0x18d0 = s.getMem 0x18d0
  keep : ∀ x, RetryWord x ∨ Bitmap.Region x ∨ A x → t.getMem x = s.getMem x

theorem Frame.for_retry (f : Frame A s t) (h : t.getReg .x2 = s.getReg .x2) :
    RetryFrame A b s t := by
  refine ⟨h,f.counter _ (by unfold Counter; decide),
    fun _ => f.counter _ (by unfold Counter; decide),?_⟩
  intro x hx
  rcases hx with retry|history|extra
  · exact f.retry _ (.inl retry)
  · exact f.retry _ (.inr history)
  · exact f _ (.inr (.inr (.inl extra)))

theorem RetryFrame.trans (f : RetryFrame A b s t) (g : RetryFrame A b t u) :
    RetryFrame A b s u :=
  ⟨g.state.trans f.state,g.paid.trans f.paid,fun h => (g.index h).trans (f.index h),
    fun x hx => (g.keep x hx).trans (f.keep x hx)⟩

/-- A traversal can stop before writing the miss tag, before restoring
the link, or immediately after the return. -/
inductive OwnerMiss (h : Height) (t : MachineState) : Prop
  | miss (pc : t.pc = h.miss) (ctrl : t.getReg .x3 = 0x100000)
      (link : t.getMem 0x100000 = h.link)
  | epilogue (pc : t.pc = h.miss + 4) (ctrl : t.getReg .x3 = 0x100000)
      (link : t.getMem 0x100000 = h.link) (tag : t.getReg .x10 = 0)
  | back (pc : t.pc = h.link) (tag : t.getReg .x10 = 0)

theorem OwnerMiss.path (site : OwnerMiss h t) :
    ∃ u k, Steps image t k k u ∧ (k = 7 ∨ k = 6 ∨ k = 4) ∧ u.pc = 0x1450 ∧
      u.getReg .x2 = t.getReg .x2 ∧ ∀ x, u.getMem x = t.getMem x := by
  cases site with
  | miss pc ctrl link =>
    obtain ⟨u,run,endAt,base,keep⟩ := Owner.miss_retry pc ctrl link
    exact ⟨u,7,run,.inl rfl,endAt,base,keep⟩
  | epilogue pc ctrl link miss =>
    obtain ⟨u,run,endAt,base,keep⟩ := Owner.return_retry pc ctrl link miss
    exact ⟨u,6,run,.inr (.inl rfl),endAt,base,keep⟩
  | back pc miss =>
    obtain ⟨u,run,endAt,base,keep⟩ := Owner.link_retry pc miss
    exact ⟨u,4,run,.inr (.inr rfl),endAt,base,keep⟩

def OwnerRetry (entry : MachineState) (q : Hash) (mark : Mark) (P : Projection)
    (n b : Nat) (st : St) (p : Place) : MachineState → Prop :=
  let a := q (SaltWire.index entry q (2^25 - (n+1)))
  let next : St := ((p,.owner)::st.1,Function.update st.2 (Refresh.pos (2^25) n) a)
  after entry q mark (withMemory entry q P) n b (.retry next)

theorem Saved.owner_failed (a : Saved A old decoded p n b s)
    (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (frame : RetryFrame A b s t) (site : OwnerMiss (Route.height p) t) :
    Piece image q (OwnerRetry entry q mark P n b st p) t 0 := by
  obtain ⟨u,_,run,_,pc,base,mem⟩ := site.path
  have paid : (u.getMem 0x18d8).toNat + b = 26 := by rw [mem,frame.paid]; exact a.paid
  have idx (hb : 0 < b) : u.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n) :=
    (mem _).trans ((frame.index hb).trans (a.index hb))
  have same (x : Word) (hx : RetryWord x ∨ Bitmap.Region x ∨ A x) : u.getMem x = old.getMem x := by
    refine (mem x).trans ((frame.keep x hx).trans ?_)
    rcases hx with retry|history|extra
    · exact a.keep _ (.inl retry)
    · exact a.keep _ (.inr history)
    · exact a.extra _ extra
  have atOwner : FailureAt u p .owner := pc
  obtain ⟨_,tail⟩ := live.failed_memory stable atOwner (base.trans (frame.state.trans a.base))
    paid idx same
  exact ⟨_,.steps run tail⟩

/-- Use the actual control registers from either possible starting point. -/
structure Control (p : Place) (s : MachineState) : Prop where
  ctrl : s.getReg .x3 = 0x100000
  link : s.getMem 0x100000 = (Route.height p).link

theorem Search.control (r : Search A old decoded p n b s t) : Control p t :=
  ⟨r.seek.seek.ctrl,r.seek.link⟩

theorem First.control (r : First A old decoded p n b q s v t) : Control p t :=
  ⟨r.resumed.control.1,r.resumed.control.2⟩

theorem Control.miss (c : Control p s) (pc : t.pc = (Route.height p).miss)
    (ctrl : t.getReg .x3 = s.getReg .x3) (link : t.getMem 0x100000 = s.getMem 0x100000) :
    OwnerMiss (Route.height p) t :=
  .miss pc (ctrl.trans c.ctrl) (link.trans c.link)

theorem Control.epilogue (c : Control p s) (pc : t.pc = (Route.height p).miss + 4)
    (ctrl : t.getReg .x3 = s.getReg .x3) (link : t.getMem 0x100000 = s.getMem 0x100000)
    (tag : t.getReg .x10 = 0) : OwnerMiss (Route.height p) t :=
  .epilogue pc (ctrl.trans c.ctrl) (link.trans c.link) tag

theorem owner_stopped (q : Hash) (pc : t.pc = h.link) (stop : t.getReg .x10 = 4) :
    Piece image q post t 0 := by
  obtain ⟨u,run,rejected,_,_⟩ := Owner.link_reject pc stop
  have closed : Piece image q (fun _ => False) t 0 :=
    ⟨_,.steps run (Scan.reject rejected)⟩
  exact closed.bind (c := 0) (fun _ bad => bad.elim)

/-- The success continuation starts at the same link as the other
branches, so the code before the owner's return is never replayed. -/
theorem Saved.owner_result (a : Saved A old decoded p n b s)
    (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (pc : t.pc = (Route.height p).link)
    (tag : t.getReg .x10 = 1 ∨ t.getReg .x10 = 0 ∨ t.getReg .x10 = 4)
    (kept : t.getReg .x10 = 0 → RetryFrame A b s t)
    (retry : ∀ u, OwnerRetry entry q mark P n b st p u → post u)
    (selected : t.getReg .x10 = 1 → Piece image q post t 0) : Piece image q post t 0 := by
  rcases tag with hit|miss|stop
  · exact selected hit
  · exact (a.owner_failed live stable (kept miss) (.back pc miss)).bind (c := 0)
      (fun u ok => ⟨0,.next (retry u ok)⟩)
  · exact owner_stopped q pc stop

end Attached.Route
end Alias29.U2752.Signer.Scan
