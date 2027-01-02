import SignOwnerRetry
import SignVisitRoute
import SignHT0Owner

/-! The offer uses the width-54 counts already saved in the live scan.
The packet, two half decodes and refusal counter leave the scan data
and the pending owner return available for the next decision. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Mark Place)
open Stores Stores.OwnerOffer
open Attached hiding count
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

variable {s t u v entry tree old decoded : MachineState} {q : Hash} {a : BitVec 256}
  {p : Place} {mark : Mark} {n b : Nat} {h : Tree}

namespace Stores.OwnerOffer.Callback

private theorem preserved (x : Word)
    (bound : x.toNat < 0x18f8 ∨ (0x1900 ≤ x.toNat ∧ x.toNat < 0x2008) ∨
      (0x10000 ≤ x.toNat ∧ x.toNat < 0x40000) ∨
      (0x50040 ≤ x.toNat ∧ x.toNat < 0x80000) ∨ 0xff6000 ≤ x.toNat) :
    Away x ∧ x ≠ 0x2008 := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · unfold OwnerOffer.Outside; omega
  · omega
  · omega
  · rintro rfl; exact absurd bound (by decide)
  · rintro rfl; exact absurd bound (by decide)

private theorem route_away (x : Word) (hx : Route.Keep VisitData.region x) :
    Away x ∧ x ≠ 0x2008 := by
  apply preserved
  rcases hx with (small|high)|bitmap|((heap|cell)|payload)|counter|fields
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · omega
  · unfold Bitmap.Region at bitmap; omega
  · unfold SavedPath.region at heap; omega
  · have := cell.bounds; omega
  · unfold Menu.payloadWords at payload; omega
  · simp only [Route.Counter,List.mem_cons,List.not_mem_nil,or_false] at counter
    rcases counter with rfl|rfl|rfl|rfl|rfl <;> decide
  · rcases fields with low|low|rfl
    · omega
    · omega
    · decide

theorem Done.route_frame (done : Done h s t a) : Route.Frame VisitData.region s t :=
  fun x hx => done.frame x (route_away x hx).1 (route_away x hx).2

theorem Done.link (done : Done h s t a) :
    t.getMem 0x100000 = s.getMem 0x100000 :=
  done.frame _ (by unfold Away OwnerOffer.Outside; decide) (by decide)

theorem Done.cursor (done : Done h s t a) : t.getMem 0x1908 = s.getMem 0x1908 :=
  done.frame _ (by unfold Away OwnerOffer.Outside; decide) (by decide)

theorem Done.path_words (done : Done h s t a) (x : Word)
    (lo : 0x50040 ≤ x.toNat) (hi : x.toNat < 0x80000) :
    t.getMem x = s.getMem x := by
  obtain ⟨away,ne⟩ := preserved x (by omega)
  exact done.frame x away ne

end Stores.OwnerOffer.Callback

namespace VisitData

/-- Complete input state at an offer. The count table is derived from
the scan projection. Pair pointers are required only on a paid call. -/
structure OfferReady (entry tree : MachineState) (mark : Mark) (old decoded : MachineState)
    (p : Place) (n b : Nat) (h : Tree) (s : MachineState) : Prop
    extends Route.Saved region old decoded p n b s where
  data : Data entry tree s mark
  pc : s.pc = h.base
  ctrl : s.getReg .x3 = 0x100000
  link : s.getMem 0x100000 = h.link
  caller : h.link = (Route.height p).link

theorem offer_ready (saved : Route.Saved region old decoded p n b s)
    (control : Route.Control p s) (start : Data entry tree s mark)
    (pc : t.pc = h.base) (caller : h.link = (Route.height p).link)
    (base : t.getReg .x2 = s.getReg .x2) (ctrl : t.getReg .x3 = s.getReg .x3)
    (link : t.getMem 0x100000 = s.getMem 0x100000) (frame : Route.Frame region s t) :
    OfferReady entry tree mark old decoded p n b h t := by
  have next := saved.move frame (base.trans saved.base)
  exact ⟨next,start.move (fun x hx => frame x (.inr (.inr (.inl hx)))),pc,ctrl.trans control.ctrl,
    (link.trans control.link).trans caller.symm,caller⟩

theorem OfferReady.ht0 (ready : OfferReady entry tree mark old decoded p n b h s) :
    OfferZero.Table s := ready.data.counts.1

structure Issued (entry tree : MachineState) (mark : Mark) (old decoded : MachineState)
    (p : Place) (n b : Nat) (h : Tree) (q : Hash) (s t : MachineState) : Prop
    extends Route.Saved region old decoded p n b t where
  start : OfferReady entry tree mark old decoded p n b h s
  more : count s ≠ 0
  run : RingRows.Run q s t 1
  done : Callback.Done h s t (q (query s))
  data : Data entry tree t mark

theorem OfferReady.after (r : OfferReady entry tree mark old decoded p n b h s)
    (more : count s ≠ 0) (run : RingRows.Run q s t 1) (d : Callback.Done h s t (q (query s))) :
    Issued entry tree mark old decoded p n b h q s t :=
  ⟨r.toSaved.move d.route_frame d.base,r,more,run,d,
    r.data.move (fun x hx => d.route_frame x (.inr (.inr (.inl hx))))⟩

theorem Issued.control (i : Issued entry tree mark old decoded p n b h q s t)
    (go : Callback.Resume h s t) : Route.Control p t :=
  ⟨go.ctrl,(i.done.link.trans i.start.link).trans i.start.caller⟩

theorem Issued.fewer (i : Issued entry tree mark old decoded p n b h q s t) :
    (count t).toNat + 1 = (count s).toNat := by
  have pos : 1 ≤ (count s).toNat :=
    Nat.pos_of_ne_zero (fun e => i.more (BitVec.eq_of_toNat_eq e))
  rw [i.done.debit,BitVec.toNat_sub_of_le (show (1 : BitVec 32) ≤ count s from pos),
    show (1 : BitVec 32).toNat = 1 from rfl]
  omega

end VisitData
end Alias29.U2752.Signer.Scan
