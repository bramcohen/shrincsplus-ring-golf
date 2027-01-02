import SignOwnerDescent
import SignMenuParameters2752
import OwnerMenu2752

/-! Execute the initial owner descent from the actual setup. The first
tip belongs to owner zero, its list is empty and both menu halves are
cold when execution started at the ring rows. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

variable {s t u : MachineState} {h : Height} {q : Hash}

theorem to_tip (pc : s.pc = 0x7164) (base : s.getReg .x2 = 0x18d0)
    (height : s.getMem 4376 = h.value) :
    ∃ t, Steps image s (h.total+h.descent) (h.total+h.descent) t ∧
      AtTip h t ∧ t.getReg .x2 = 0x18d0 ∧ t.getMem 0x100000 = h.link ∧
      t.getMem 0x100008 = s.getMem 4320 ∧ t.getMem 0x2008 = s.getMem 4320 ∧
      t.getMem 0x18f8 = 0 ∧ Survives s t := by
  obtain ⟨u,prep,seek,inst,ctrl,link,pos,copy,pad,mem⟩ := to_seek_installed pc base height
  obtain ⟨t,run,tip,keep⟩ := seek.first_tip inst
  exact ⟨_,prep.trans run,tip,(keep.regs _ (by decide)).trans ctrl,
    (congrFun keep.mem _).trans link,(congrFun keep.mem _).trans pos,
    (congrFun keep.mem _).trans copy,(congrFun keep.mem _).trans pad,
    fun a ne away => (congrFun keep.mem _).trans (mem a ne away)⟩

theorem AtTip.entry (tip : AtTip h t) (base : t.getReg .x2 = 0x18d0) (a : Menu.Parameters t) :
    OwnerMenu.Entry t h.tip h.firstFrame h.firstList 0 := by
  have port := tip.port
  simp only [ports,Prod.mk.injEq] at port
  obtain ⟨mode,src,len,dst⟩ := port
  have owner : OwnerTip.read t (h.firstFrame+40) = 0 := tip.empty.number
  refine ⟨⟨tip.empty.ptr,?_,tip.empty.start,?_,?_,?_,?_⟩,?_,tip.pc,?_,?_,?_,?_,
    by decide,⟨base,mode,src,len,dst⟩,a.table,a.digits⟩
  · cases h <;> decide
  · rw [Nat.mul_zero,Nat.add_zero]; exact tip.empty.finish
  · cases h <;> decide
  · cases h <;> decide
  · cases h <;> decide
  · cases h <;> unfold OwnerMenu.Site <;> decide
  · cases h <;> decide
  · cases h <;> decide
  · cases h <;> decide
  · rw [owner]; decide

/-- The seek state carries the cached flags and all earlier ring records.
The descent preserves the entire memory. -/
structure FirstVisit (h : Height) (s t : MachineState) : Prop where
  tip : AtTip h t
  prior : ∃ v, Menu.AtSeek h s v ∧ TopSeek.Kept v t
  params : Menu.Parameters t
  entry : OwnerMenu.Entry t h.tip h.firstFrame h.firstList 0
  clear : Menu.Clear 0 t

attribute [local irreducible] RingRows.price

theorem from_ring (q : Hash) (a : Menu.Parameters s) (pc : s.pc = 0x69cc)
    (base : s.getReg .x2 = 0x18d0) (height : s.getMem 4376 = h.value) :
    ∃ t, RingRows.Run q s t (RingRows.price h.value.toNat 44) ∧ FirstVisit h s t := by
  obtain ⟨v,r,inst,first⟩ := Menu.to_seek_installed q a pc base height
  obtain ⟨t,run,tip,keep⟩ := first.seek.first_tip inst
  have params := first.parameters.keep (t := t) (fun x _ => congrFun keep.mem x)
    (congrFun keep.mem _)
  have count : 0 < h.count := by cases h <;> decide
  exact ⟨_,r.trans (.steps run),tip,⟨v,first,keep⟩,params,
    tip.entry ((keep.regs _ (by decide)).trans first.state) params,
    fun i hi => (congrFun keep.mem _).trans (first.clear _ count i hi)⟩

theorem FirstVisit.price (v : FirstVisit h s t) :
    Menu.price (OwnerMenu.args t h.firstFrame h.firstList 0) t = 49 := by
  apply Menu.Clear.price _ v.entry.valid v.params
  have number : OwnerTip.read t (h.firstFrame+40) = 0 := v.tip.empty.number
  simp only [OwnerMenu.args,number]
  exact v.clear

structure Resumed (h : Height) (q : Hash) (s t : MachineState) : Prop where
  pc : t.pc = TopSeek.loc h.seek 18
  node : t.getReg .x4 = atByte h.firstFrame
  pass : t.getReg .x7 = 0
  twin : t.getReg .x26 = 0
  radix : t.getReg .x27 = 131
  start : OwnerTip.read t h.firstFrame = h.firstList
  finish : OwnerTip.read t (h.firstFrame+4) = h.firstList+32
  fresh : OwnerTip.read t (h.firstList+28) = 0
  visit : ∃ v w, FirstVisit h s v ∧ OwnerMenu.Result q v w t h.tip h.firstFrame h.firstList 0

theorem FirstVisit.resume (v : FirstVisit h s t) {w : MachineState}
    (r : OwnerMenu.Result q t w u h.tip h.firstFrame h.firstList 0) : Resumed h q s u := by
  refine ⟨?_,(r.saved _ (by decide)).trans v.tip.empty.ptr,
    (r.saved _ (by decide)).trans v.tip.pass,?_,r.divisor.trans v.tip.radix,
    r.start,?_,?_,t,w,v,r⟩
  · rw [r.pc,OwnerTip.dispatch,if_pos v.tip.pass]; cases h <;> rfl
  · exact r.twins.trans v.tip.twin
  · simpa only [Nat.mul_zero,Nat.add_zero] using r.last
  · simpa only [Nat.mul_zero,Nat.add_zero,OwnerMenu.plan,OwnerTip.search,
      Option.isSome_none,Bool.false_eq_true,if_false] using r.twin

/-- The two cold halves receive 48 blocks together and the root receives
one more. The postcondition retains the actual HASH setup and result. -/
theorem first_menu (q : Hash) (a : Menu.Parameters s) (pc : s.pc = 0x69cc)
    (base : s.getReg .x2 = 0x18d0) (height : s.getMem 4376 = h.value) :
    PaidSign.Piece image q (Resumed h q s) s (RingRows.price h.value.toNat 44 + 49) := by
  obtain ⟨t,run,v⟩ := from_ring q a pc base height
  refine (run.piece (post := Eq t) rfl).bind ?_
  rintro _ rfl
  have menu := OwnerMenu.priced q v.entry
  rw [v.price] at menu
  refine PaidSign.Piece.bind (c := 0) menu ?_
  rintro u ⟨w,r⟩
  exact ⟨0,.next (v.resume r)⟩

end Alias29.U2752.Signer.Scan.Stores.Owner
