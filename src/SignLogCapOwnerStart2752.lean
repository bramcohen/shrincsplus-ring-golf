import SignLogCapOwnerKeep2752

/-! See docs/reduction/LogCapOwnerStart2752.md. -/
namespace Alias29.U2752.LogCap.OwnerStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan
open Stores.Owner (Height OutsideMenu)
open Stores.Owner.LogRows (Dispatched Beyond dispatchInstalled)
open RingRows.LogCharge (SideWord SideFrame to_clear_side price_bound)
open Attached.Route (Ring height)
open SignerLog (image)
open SignerLog.Scan.TargetStages (SearchStart search_start AtSelect select_start)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
attribute [local irreducible] RingRows.price

def Installation (d : Height) (t : MachineState) :=
  ∃ v : MachineState, v.pc = d.entry ∧ v.getReg .x2 = 0x18d0 ∧ v.getReg .x1 = d.link ∧
    v.getReg .x11 = v.getMem 4320 ∧ Stores.Owner.LogRows.Ready d v t ∧
    Steps image v (d.cost+390) (d.cost+390) t

structure Start (z tree : MachineState) (h : Hash) (mark : Mark) (fs : History Place)
    (i j : ℕ) (p : Place) (s t : MachineState) : Prop where
  search : SearchStart (height p) s t
  installed : Installation (height p) t
  retry : Retry z tree h mark fs i j p t

variable {z tree old dec s u v t : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {d : Height}

theorem side_dispatch (side : SideFrame s u) (sel : AtSelect d u v)
    (out : Dispatched d v t) : SideFrame s t := by
  obtain ⟨w,a,_,_,_,_,mem⟩ := out.tree
  intro x hx
  have low : x.toNat < 0x80000 := by unfold SideWord at hx; omega
  have ne : x ≠ 0x2008 := by rintro rfl; exact absurd hx (by unfold SideWord; decide)
  have pad : x ≠ 0x18f8 := by rintro rfl; exact absurd hx (by unfold SideWord; decide)
  exact (a.frame x ⟨ne,.inl (by omega),.inl (by omega)⟩ (.inl (by omega))).trans
    ((mem x pad).trans ((sel.frame x (.inl low)).trans (side x hx)))

theorem physical_tight (a : ScanAt z tree h mark fs i j old)
    (r : Ring extra old dec p (2^25-(i+1)) (26-(j+1)) s) (tab : HasCounts s) :
    FixedSegment image h (Start z tree h mark fs i j p s) s 807293 32881286 := by
  have lo : 4 ≤ (height p).value.toNat := by cases height p <;> decide
  have hi : (height p).value.toNat ≤ 6 := by cases height p <;> decide
  obtain ⟨u,path,done,side⟩ := to_clear_side h r.pc r.base (congrArg BitVec.toNat r.height)
    lo hi r.parameters.caps
  obtain ⟨v,clear,sel⟩ := select_start (d := height p) h done
  obtain ⟨t,run,out,w,pc,steps,ready,stack,pos⟩ := dispatchInstalled sel.pc sel.stack sel.depth
  have seek := search_start r.parameters ⟨u,done,sel⟩ out
  have trace : Installation (height p) t :=
    ⟨w,pc,stack,ready.link.symm.trans seek.ready.link,pos,ready,steps⟩
  have retry := (from_ring a r tab).move (keep seek (side_dispatch side sel out))
  let post := Start z tree h mark fs i j p s
  have last : FixedSegment image h post v 0 3519 := by
    have final : post t := ⟨seek,trace,retry⟩
    exact (FixedSegment.steps run (FixedSegment.next (h := h) (post := post) final)).weaken
      le_rfl (by cases height p <;> decide)
  have front := (path.trans clear).segment (fun w => w = v) rfl
  have joined := front.bind (final := post) (b' := 0) (o' := 3519)
    (fun w e => by change w = v at e; subst w; exact last)
  exact joined.weaken (price_bound lo hi) (by decide)

theorem physical (a : ScanAt z tree h mark fs i j old)
    (r : Ring extra old dec p (2^25-(i+1)) (26-(j+1)) s) (tab : HasCounts s) :
    FixedSegment image h (Start z tree h mark fs i j p s) s 807293 45051910 := by
  exact (physical_tight a r tab).weaken le_rfl (by decide)

#print axioms side_dispatch
#print axioms physical_tight
#print axioms physical
end Alias29.U2752.LogCap.OwnerStart
