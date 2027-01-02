import SignLogCapLowerRows2752
import SignStoreOwnerTree
import SignLogCapOwnerClear2752
import SignLogMenuSeek2752

namespace Alias29.U2752.LogCap.OwnerStart
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog.Refusal (Row Region)
open SignerLog.Scan (Both SavedFor)
open Signer.Scan.Stores.Owner (Height)
open Signer.Scan.Attached.Route (Ring)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
def saved (x : Word) : Prop :=
  StableWord x ∨ Region x ∨ x = 0x18d0 ∨ x = 0x18d8 ∨ x = 4320

def row : Height → Row
  | .four => .owner4
  | .five => .owner5
  | .six => .owner6

structure Retry (z tree : MachineState) (h : Hash) (mark : Mark) (fs : History Place)
    (i j : ℕ) (p : Place) (s : MachineState) : Prop where
  live : Active i j
  order : j ≤ i
  ix : s.getMem 0x18d0 = BitVec.ofNat 64 (i+1)
  paid : (s.getMem 0x18d8).toNat = j+1
  len : fs.length = j
  both : Both fs s
  carry : Carry z tree h mark s
  pos : SavedFor s p .owner

variable {z tree old dec s t : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place}

theorem from_ring (a : ScanAt z tree h mark fs i j old)
    (r : Ring extra old dec p (2^25-(i+1)) (26-(j+1)) s) (tab : HasCounts s) :
    Retry z tree h mark fs i j p s := by
  have live := a.live
  unfold Active at live
  refine ⟨a.live,a.order,?_,?_,a.length,?_,?_,?_⟩
  · have ix := r.index (by omega)
    rw [show 2^25 - (2^25-(i+1)) = i+1 by omega] at ix
    exact ix
  · have := r.paid
    omega
  · apply a.both.frame
    rintro x (first|second|log)
    · exact r.keep x (.inr (.inl first))
    · exact r.keep x (.inr (.inr second))
    · exact r.extra x (.inr log)
  · apply a.carry.of_counts tab
    rintro x (retry|other)
    · exact r.keep x (.inl retry)
    · exact r.extra x (.inl other)
  · exact (congrArg BitVec.toNat (r.fields 4320 (.inl (by decide)))).trans
      (SignerLog.Scan.packed_pos r.coords)

theorem Retry.move (a : Retry z tree h mark fs i j p s)
    (keep : ∀ x, saved x → t.getMem x = s.getMem x) : Retry z tree h mark fs i j p t := by
  refine ⟨a.live,a.order,(keep _ (.inr (.inr (.inl rfl)))).trans a.ix,?_,a.len,
    a.both.frame (fun x hx => keep x (.inr (.inl hx))),
    a.carry.transfer (fun x hx => keep x (.inl hx)),?_⟩
  · rw [keep _ (.inr (.inr (.inr (.inl rfl)))),a.paid]
  · exact (congrArg BitVec.toNat (keep 4320 (.inr (.inr (.inr (.inr rfl)))))).trans a.pos

theorem Retry.back (a : Retry z tree h mark fs i j p s) {d : Height}
    (pc : s.pc = d.link) (stack : s.getReg .x2 = 0x18d0) :
    Back z tree h mark fs i j p (row d) s :=
  ⟨by cases d <;> exact pc,stack,a.live,a.order,a.ix,a.paid,a.len,a.both,a.carry,
    by cases d <;> exact a.pos⟩
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan
open Stores.Owner (Height)
open RingRows.LogCharge (SideWord SideFrame)
open SignerLog.Scan.TargetStages (SearchStart)
variable {s t : MachineState} {d : Height} {x : Word}

theorem stable (a : SearchStart d s t) (side : SideFrame s t) (hx : StableWord x) :
    t.getMem x = s.getMem x := by
  rcases hx with (retry|path|seed|pack)|cell
  · exact a.ready.retry x retry
  · apply a.storage
    unfold SavedPath.region at path
    unfold RingRows.InputStorage RingRows.PathStorage RingRows.Storage
    omega
  · apply side
    rcases seed with rfl|rfl <;> unfold SideWord <;> decide
  · have := pack.bounds
    by_cases low : x.toNat < 5040
    · exact a.ready.fields x (by omega) (by omega)
    · apply a.storage
      unfold RingRows.InputStorage RingRows.PathStorage RingRows.Storage
      omega
  · have := cell.bounds
    exact a.storage x (.inl (.inl (.inl (by omega))))

theorem keep (a : SearchStart d s t) (side : SideFrame s t) :
    ∀ x, saved x → t.getMem x = s.getMem x := by
  rintro x (st|(first|second|⟨i,hi,rfl⟩)|rfl|rfl|rfl)
  · exact stable a side st
  · exact a.ready.history _ (.inl first)
  · exact a.ready.history _ (.inr second)
  · apply side
    unfold SideWord
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · exact a.ready.saved _ (by decide) (by decide) (by decide)
  · exact a.ready.saved _ (by decide) (by decide) (by decide)
  · exact a.ready.fields _ (by decide) (by decide)

theorem tip_inputs (a : SearchStart d s t) :
    Stores.Menu.Table t ∧ (∀ j < 2, Signer.MenuMiss.degree t j ≤ 7) ∧
      ∀ o < d.count, Stores.Menu.Clear o t :=
  ⟨a.ready.parameters.table,a.ready.parameters.digits,a.ready.clear⟩
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.LogRows (Dispatched dispatchInstalled)
open RingRows.LogCharge (SideWord SideFrame to_clear_side price_bound)
open Attached.Route (Ring height)
open SignerLog (image)
open SignerLog.Scan.TargetStages (SearchStart search_start AtSelect select_start)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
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
end

end Alias29.U2752.LogCap.OwnerStart
