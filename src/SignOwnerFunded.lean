import SignOwnerCredit
import SignMenuRouteFirst

/-! Carry the actual offer allowance from height dispatch through the
initial cold menu call, together with the visit memory projection. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

namespace Stores.Menu
open Owner (Height)
variable {s : MachineState}

/-- The same run installs the owner rows, writes the offer credit and
preserves the salt and path words needed by the packer. -/
theorem to_seek_funded_inputs (q : Hash) (a : Parameters s) (pc : s.pc = 0x69cc)
    (base : s.getReg .x2 = 0x18d0) {height : Height} (ht : s.getMem 4376 = height.value) :
    ∃ t, RingRows.Run q s t (RingRows.price height.value.toNat 44) ∧
      t.getWord32 0x100010 = 722181 ∧ Owner.Installed height t ∧ AtSeek height s t ∧
      (∀ x, RingRows.InputStorage x → t.getMem x = s.getMem x) := by
  have lo : 4 ≤ height.value.toNat := by cases height <;> decide
  have hi : height.value.toNat ≤ 6 := by cases height <;> decide
  have pos : 0 < height.count := by cases height <;> decide
  have lim : height.count ≤ 64 := by cases height <;> decide
  obtain ⟨u,r,d,fields,records,storage⟩ :=
    RingRows.to_menu_inputs q pc base (congrArg BitVec.toNat ht) lo hi a.caps
  have count : (u.getReg .x26).toNat = height.count := by rw [d.owners]; cases height <;> rfl
  obtain ⟨v,e,p,b,m,f⟩ := Owner.clear d.pc pos lim count
  have atHeight : v.getMem 4376 = height.value :=
    (m _ (by unfold Owner.OutsideMenu; decide)).trans (BitVec.eq_of_toNat_eq d.height)
  obtain ⟨t,w,c,inst,k,link,position,_,_,g⟩ := Owner.to_seek_installed p (b.trans d.state) atHeight
  have credit := Owner.Credit.readback p (b.trans d.state) atHeight w
  have low (x : Word) (hx : x.toNat ≤ 0x1920) (ne : x ≠ 0x18f8) :
      t.getMem x = u.getMem x := by
    refine (g x ne ⟨?_,.inl (by omega),.inl (by omega)⟩).trans (m _ (.inl (by omega)))
    rintro rfl; exact absurd hx (by decide)
  have retry (x : Word) (hx : RetryWord x) : t.getMem x = s.getMem x := by
    refine (g.retry _ hx).trans ((m _ ?_).trans (d.retry x hx))
    rcases hx with small|high
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at small
      rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Owner.OutsideMenu <;> decide
    · exact .inr (by omega)
  have unchanged (x : Word) (lx : 4192 ≤ x.toNat) (ux : x.toNat < 5184) :
      t.getMem x = s.getMem x := by
    refine (low _ (by omega) ?_).trans (fields x lx ux)
    rintro rfl; exact absurd ux (by decide)
  refine ⟨t,r.trans (.steps (e.trans w)),credit,inst,⟨c,k,link,?_,?_,?_,retry,?_,?_,unchanged,?_⟩,?_⟩
  · exact position.trans ((m _ (by unfold Owner.OutsideMenu; decide)).trans
      (fields _ (by decide) (by decide)))
  · exact a.keep (.of_retry retry) (unchanged _ (by decide) (by decide))
  · intro o ho j hj
    exact (g.menu _ (by omega)).trans (f _ (by omega))
  · intro x hx
    refine (g.history _ hx).trans ((m x (.inl ?_)).trans (d.history x hx))
    unfold Bitmap.Region at hx
    omega
  · intro x lx ux ne
    exact (low x ux ne).trans (d.saved x lx ux)
  · intro i hi
    have bound := RingMeta.slot_nat hi
    refine (low _ (by omega) ?_).trans (records i hi)
    intro he
    rw [he,show (0x18f8 : Word).toNat = 0x18f8 from rfl] at bound
    omega
  · intro x hx
    refine (g x ?_ ?_).trans ((m x ?_).trans (storage _ hx))
    · rintro rfl; exact absurd hx (by unfold RingRows.InputStorage RingRows.PathStorage RingRows.Storage; decide)
    · refine ⟨?_,?_,?_⟩
      · rintro rfl; exact absurd hx (by unfold RingRows.InputStorage RingRows.PathStorage RingRows.Storage; decide)
      all_goals unfold RingRows.InputStorage RingRows.PathStorage RingRows.Storage at hx; omega
    · unfold Owner.OutsideMenu; unfold RingRows.InputStorage RingRows.PathStorage RingRows.Storage at hx; omega

/-- The control word is read from the same run that installs the rows.
Only the counters outside the owner's frame are carried as storage. -/
theorem to_seek_funded (q : Hash) (a : Parameters s) (pc : s.pc = 0x69cc)
    (base : s.getReg .x2 = 0x18d0) {height : Height} (ht : s.getMem 4376 = height.value) :
    ∃ t, RingRows.Run q s t (RingRows.price height.value.toNat 44) ∧
      t.getWord32 0x100010 = 722181 ∧ Owner.Installed height t ∧ AtSeek height s t ∧
      (∀ x, RingRows.Storage x → t.getMem x = s.getMem x) := by
  obtain ⟨t,run,credit,inst,seek,frame⟩ := to_seek_funded_inputs q a pc base ht
  exact ⟨t,run,credit,inst,seek,fun x hx => frame x (.inl (.inl hx))⟩

#print axioms to_seek_funded_inputs
#print axioms to_seek_funded
end Stores.Menu

namespace Attached.Route
open Stores
variable {A : Word → Prop} {old decoded s v : MachineState} {p : Place} {n b : Nat}

theorem Search.first_count (r : Search A old decoded p n b s v) (q : Hash)
    (support : ∀ x, A x → Retained x) :
    Piece image q (fun t => t.getMem 0x100010 = v.getMem 0x100010 ∧
      First A old decoded p n b q s v t) v 49 := by
  obtain ⟨w,step,keep,start⟩ := r.descend
  have prior := r.toSaved.move (t := w) (fun x _ => congrFun keep.mem x) start.entry.ports.state
  have menu := OwnerMenu.priced q start.entry
  rw [start.price] at menu
  have paid : Piece image q (fun t => t.getMem 0x100010 = v.getMem 0x100010 ∧
      First A old decoded p n b q s v t) w 49 := by
    refine PaidSign.Piece.bind (c := 0) menu ?_
    rintro t ⟨u,out⟩
    have number : OwnerTip.read w ((height p).firstFrame+40) = 0 := start.tip.empty.number
    have bound : (height p).count ≤ 64 := by cases height p <;> decide
    have count : t.getMem 0x100010 = w.getMem 0x100010 := by
      have lo := start.entry.frame_lo
      have list := start.entry.list_lo
      refine out.frame _ (start.entry.outside _ (by decide)) ?_ (.inl ?_) ?_
      · change 0x100010 ≠ _; omega
      · change 0x100010 < _; omega
      · intro i eq
        have := (OwnerTip.search_found eq).1
        change 0x100010 ≠ _
        omega
    refine ⟨0,.next ⟨count.trans (congrFun keep.mem _),out.move start.entry support prior,r,start.resume out,
      (out.cursor start.entry).trans ((congrFun keep.mem _).trans r.cursor),?_,?_,?_⟩⟩
    · intro o pos lim
      exact out.clear start.entry (by omega) (by omega)
        (fun i hi => (congrFun keep.mem _).trans (r.seek.clear o lim i hi))
    · intro x lo hi
      exact (out.fixed start.entry x (by omega)).trans (congrFun keep.mem x)
    · intro x lo hi
      let o := (x.toNat - 0x80000) / 8192
      have ho : o < 64 := by unfold o; omega
      have ne : o ≠ OwnerTip.read w ((height p).firstFrame+40) := by unfold o; omega
      exact (out.other start.entry ho ne x (by unfold MenuMiss.menu o; omega)
        (by unfold MenuMiss.menu o; omega)).trans (congrFun keep.mem x)
  obtain ⟨_,tail⟩ := paid
  exact ⟨_,.steps step tail⟩

/-- Keep the search witness and the full packer input frame at the
very seek where the owner has all its offers. -/
theorem Ring.seek_funded_inputs (r : Ring A old decoded p n b s) (q : Hash)
    (support : ∀ x, A x → RingRows.Storage x) :
    ∃ v, RingRows.Run q s v (RingRows.price (height p).value.toNat 44) ∧
      Search A old decoded p n b s v ∧ v.getWord32 0x100010 = 722181 ∧
      (∀ x, RingRows.InputStorage x → v.getMem x = s.getMem x) := by
  obtain ⟨v,path,credit,inst,seek,frame⟩ :=
    Stores.Menu.to_seek_funded_inputs q r.parameters r.pc r.base r.height
  have storage : ∀ x, RingRows.Storage x → v.getMem x = s.getMem x :=
    fun x hx => frame x (.inl (.inl hx))
  have next := r.toSaved.move (Frame.seek support seek storage) seek.state
  exact ⟨v,path,⟨next,r,inst,seek,
    (seek.saved 0x1908 (by decide) (by decide) (by decide)).trans r.cursor,storage⟩,
    credit,frame⟩

/-- Read back the offer limit written by the real owner setup and kept
through the first menu call. -/
theorem Ring.first_funded (r : Ring A old decoded p n b s) (q : Hash)
    (bounds : ∀ x, A x → Retained x) (support : ∀ x, A x → RingRows.Storage x) :
    Piece image q (fun t => t.getWord32 0x100010 = 722181 ∧
      ∃ v, First A old decoded p n b q s v t) s
      (RingRows.price (height p).value.toNat 44 + 49) := by
  obtain ⟨v,path,search,credit,_⟩ := r.seek_funded_inputs q support
  refine (path.piece (post := Eq v) rfl).bind ?_
  rintro _ rfl
  refine PaidSign.Piece.bind (c := 0) (search.first_count q bounds) ?_
  rintro t ⟨same,done⟩
  refine ⟨0,.next ⟨?_,v,done⟩⟩
  change extractWord32 (t.getMem 0x100010) 0 = _
  rw [same]
  exact credit

#print axioms Search.first_count
#print axioms Ring.seek_funded_inputs
#print axioms Ring.first_funded
end Attached.Route
end Alias29.U2752.Signer.Scan
