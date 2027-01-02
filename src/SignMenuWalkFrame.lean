import SignMenuRoutePair

/-! Preserve the control link and outstanding offer count in addition
to the scan's retained words. These equalities compose directly from
the initial seek, or from any previous endpoint of the same walk. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {A : Word → Prop} {old decoded s t v u w : MachineState} {p : Place} {n b : Nat}
  {entry : MachineState} {q : Hash} {a : BitVec 256} {mark : Mark}
  {P : Projection} {st : St} {budget : Layer → Nat}

structure WalkFrame (A : Word → Prop) (s t : MachineState) : Prop where
  base : t.getReg .x2 = s.getReg .x2
  ctrl : t.getReg .x3 = s.getReg .x3
  link : t.getMem 0x100000 = s.getMem 0x100000
  credits : t.getMem 0x100010 = s.getMem 0x100010
  frame : Frame A s t

theorem WalkFrame.trans (k : WalkFrame A s t) (j : WalkFrame A t u) : WalkFrame A s u :=
  ⟨j.base.trans k.base,j.ctrl.trans k.ctrl,j.link.trans k.link,j.credits.trans k.credits,
    fun x hx => (j.frame x hx).trans (k.frame x hx)⟩

theorem WalkFrame.symm (k : WalkFrame A s t) : WalkFrame A t s :=
  ⟨k.base.symm,k.ctrl.symm,k.link.symm,k.credits.symm,fun x hx => (k.frame x hx).symm⟩

theorem WalkFrame.kept (k : TopSeek.Kept s t) : WalkFrame A s t :=
  ⟨k.regs _ (by decide),k.regs _ (by decide),congrFun k.mem _,congrFun k.mem _,
    fun x _ => congrFun k.mem x⟩

theorem WalkFrame.outside (support : ∀ x, A x → Retained x)
    (regs : RegsPreserved TopSeek.scratch s t)
    (mem : ∀ x : Word, x.toNat < 0x101000 ∨ 0x103000 ≤ x.toNat → t.getMem x = s.getMem x) :
    WalkFrame A s t :=
  ⟨regs _ (by decide),regs _ (by decide),mem _ (by decide),mem _ (by decide),
    Frame.outside support mem⟩

theorem WalkFrame.menu {pc : Word} {f z : Nat} (support : ∀ x, A x → Retained x)
    (e : OwnerMenu.Entry s pc f z 0) (out : OwnerMenu.Result q s u t pc f z 0) :
    WalkFrame A s t := by
  have keep (x : Word) (lo : 0x100000 ≤ x.toNat) (hi : x.toNat < 0x101000) :
      t.getMem x = s.getMem x := by
    have := e.frame_lo
    have := e.list_lo
    exact out.frame x (e.outside x lo) (by omega) (.inl (by omega)) (fun i eq => by cases eq)
  exact ⟨out.ports.state.trans e.ports.state.symm,out.saved _ (by decide),
    keep _ (by decide) (by decide),keep _ (by decide) (by decide),out.retained e support⟩

theorem FirstTrace.walkFrame (r : FirstTrace A old decoded p n b q s v t)
    (support : ∀ x, A x → Retained x) : WalkFrame A v t := by
  obtain ⟨_,_,_,keep,visit,out⟩ := r.trace
  exact (WalkFrame.kept keep).trans (.menu support visit.entry out)

theorem Second.walkFrame (r : Second A old decoded p n b q s v t)
    (support : ∀ x, A x → Retained x) : WalkFrame A v t := by
  obtain ⟨_,_,_,first,_,visit,out,_⟩ := r.trace
  exact ((first.walkFrame support).trans (.outside support visit.regs visit.outside)).trans
    (.menu support visit.entry out)

theorem Comparison.walkFrame (c : Comparison A old decoded p n b q s v t)
    (support : ∀ x, A x → Retained x) : WalkFrame A v t := by
  obtain ⟨_,second,_,comp,_⟩ := c.trace
  exact (second.walkFrame support).trans (.outside support comp.regs comp.outside)

theorem FirstPair.walkFrame (r : FirstPair A old decoded p n b q s v t)
    (support : ∀ x, A x → Retained x) : WalkFrame A v t := by
  rcases r.outcome with ⟨c,_⟩|⟨_,_,c,_,_,_,out⟩
  · exact c.walkFrame support
  · exact (c.walkFrame support).trans ⟨out.inserted.regs _ (by decide),
      out.inserted.regs _ (by decide),out.keep _ (by decide),out.keep _ (by decide),
      Frame.matched support out⟩

end Alias29.U2752.Signer.Scan.Attached.Route
