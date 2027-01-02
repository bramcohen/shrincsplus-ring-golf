import SignRouteTipSlot

/-! With no older records, the first twin test cannot set a flag.
The zero mode resumes at instruction 18 of seek after saving END. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (cut addr seekPC)
open TopHash (stored)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

variable {l : Layer} {s t u r z : MachineState} {h : Hash}

structure Saved (l : Layer) (a : BitVec 256) (t z : MachineState) : Prop where
  pc : z.pc = TopSeek.loc (seekPC l) 18
  regs : RegsPreserved [.x8,.x9,.x16,.x19] t z
  record : z.getReg .x8 = headSlot l
  cursor : z.getReg .x16 = headSlot l + 32
  start : (extractWord32 (z.getMem (addr (cut l))) 0).zeroExtend 64 = headSlot l
  finish : (extractWord32 (z.getMem (addr (cut l))) 1).toNat = (headSlot l).toNat + 32
  lo : z.getMem (headSlot l) = a.extractLsb' 0 64
  hi : z.getMem (headSlot l + 8) = high l a
  links : z.getMem (headSlot l + 16) = 0
  flags : z.getMem (headSlot l + 24) = 0
  mem : ∀ x : Word, x ≠ addr (cut l) →
    (x.toNat < (headSlot l).toNat ∨ (headSlot l).toNat + 32 ≤ x.toNat) →
    z.getMem x = t.getMem x

/-- A first insertion at an arbitrary tip frame with parent modulus one. -/
structure SavedAt (l : Layer) (p dst : Word) (a : BitVec 256) (t z : MachineState) : Prop where
  pc : z.pc = TopSeek.loc (seekPC l) 18
  regs : RegsPreserved [.x8,.x9,.x16,.x19] t z
  record : z.getReg .x8 = dst
  cursor : z.getReg .x16 = dst + 32
  start : (extractWord32 (z.getMem p) 0).zeroExtend 64 = dst
  finish : (extractWord32 (z.getMem p) 1).toNat = dst.toNat + 32
  lo : z.getMem dst = a.extractLsb' 0 64
  hi : z.getMem (dst + 8) = high l a
  links : z.getMem (dst + 16) = 0
  flags : z.getMem (dst + 24) = 0
  mem : ∀ x : Word, x ≠ p →
    (x.toNat < dst.toNat ∨ dst.toNat + 32 ≤ x.toNat) →
    z.getMem x = t.getMem x

theorem Vacant.save {p dst : Word} {a : BitVec 256} (out : Vacant l p dst a t) :
    ∃ z k, Steps image t k (k+15) z ∧ k ≤ 23 ∧ SavedAt l p dst a t z := by
  have below : p.toNat < dst.toNat := by
    have bound := out.space.nodeBefore
    rw [out.ptr,out.dest] at bound
    omega
  have upper : dst.toNat + 32 ≤ MEMORY_BYTES := out.dest ▸ out.space.dest.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  obtain ⟨go,pc,kept,ptr,_,ready⟩ := out.store
  let v := stored t (codeBase l)
  have node : v.getReg .x4 = p := (kept _ (by decide)).trans out.ptr
  have mode : v.getReg .x7 = 0 := (kept _ (by decide)).trans out.batch
  obtain ⟨z,k,step,cap,w⟩ := OwnerMatched.scan (site l) pc ready
  obtain ⟨y,res,flag,after⟩ := w.scan
  rcases res with ⟨_,same,unchanged⟩|⟨i,hi,_⟩
  case inr => omega
  have step' : Steps image v (k+3) (k+3) z := by
    rw [mode] at step
    exact step
  have reg : RegsPreserved [.x8,.x9,.x16,.x19] t z := by
    intro j hj
    by_cases flagReg : j = .x26
    · subst j
      exact flag.trans (same.trans (kept _ hj))
    exact (w.regs j (by simp only [List.mem_cons,List.not_mem_nil] at hj ⊢; tauto)).trans (kept _ hj)
  have outside (x : Word)
      (gap : x.toNat < dst.toNat ∨ dst.toNat + 32 ≤ x.toNat) :
      v.getMem x = t.getMem x := by
    have outside (d : Word) (hd : d.toNat < 32) : x ≠ dst + d := by
      intro e
      rw [e,BitVec.toNat_add_of_lt (by omega)] at gap
      omega
    rw [show v = stored t (codeBase l) from rfl,out.store_mem x,if_neg (outside _ (by decide)),if_neg (outside _ (by decide)),
      if_neg (outside _ (by decide)),if_neg (by rintro rfl; omega)]
  have start : (extractWord32 (z.getMem p) 0).zeroExtend 64 = dst := by
    have eq := w.start
    rw [node] at eq
    rw [eq,outside _ (.inl below),←out.ptr]
    exact out.start
  have read (x : Word) (hx : x ≠ p) : z.getMem x = v.getMem x :=
    (after x (by rw [node]; exact hx)).trans (unchanged x)
  have apart (d : Word) (hd : d.toNat < 32) : dst + d ≠ p := by
    intro e
    rw [← e,BitVec.toNat_add_of_lt (by omega)] at below
    omega
  have ne (d e : Word) (h : d ≠ e) : dst + d ≠ dst + e :=
    fun eq => h ((BitVec.add_right_inj _).mp eq)
  have ne0 (d : Word) (h : 0 ≠ d) : dst ≠ dst + d := by
    simpa using ne 0 d h
  have mem (x : Word) (hx : x ≠ p) :=
    (read x hx).trans (out.store_mem x)
  refine ⟨z,18+(k+3),?_,by omega,?_,reg,?_,?_,start,?_,?_,?_,?_,?_,?_⟩
  · rw [show 18 + (k+3) + 15 = 33 + (k+3) by omega]
    exact go.trans step'
  · rw [w.pc,OwnerMatched.destination,mode,if_pos rfl]
  · exact (w.regs _ (by decide)).trans ptr
  · rw [w.cursor,mode,if_pos rfl,ptr]
  · have endEq := w.newEnd
    rw [node,ptr] at endEq
    exact endEq
  · rw [mem _ (by simpa using apart 0 (by decide)),if_neg (ne0 _ (by decide)),
      if_neg (ne0 _ (by decide)),if_neg (ne0 _ (by decide)),if_pos rfl]
  · rw [mem _ (apart _ (by decide)),if_neg (ne _ _ (by decide)),
      if_neg (ne _ _ (by decide)),if_pos rfl]
  · rw [mem _ (apart _ (by decide)),if_neg (ne _ _ (by decide)),if_pos rfl]
  · rw [mem _ (apart _ (by decide)),if_pos rfl]
  · intro x hx gap
    exact (read x hx).trans (outside x gap)

theorem Landed.save (out : Landed h l u s t) (init : Initial l r u s) :
    ∃ z k, Steps image t k (k+15) z ∧ k ≤ 23 ∧ Saved l (firstAnswer l h u) t z := by
  obtain ⟨z,k,run,lim,res⟩ := (out.vacant (out.firstSlot init)).save
  exact ⟨z,k,run,lim,res.pc,res.regs,res.record,res.cursor,res.start,res.finish,
    res.lo,res.hi,res.links,res.flags,res.mem⟩

variable {a : BitVec 256}

theorem Saved.transfer (out : Saved l a t z) : Transfer t z := by
  obtain ⟨lo,hi,_⟩ := head_span l
  have frame (x : Word) (hx : x.toNat ≤ 0xb2010 ∨ 0xff6000 ≤ x.toNat)
      (ne : x ≠ addr (cut l)) := out.mem x ne (by omega)
  refine ⟨out.regs _ (by decide),frame _ (by decide) (by cases l <;> decide),
    frame _ (by decide) (by cases l <;> decide),?_⟩
  intro x safe
  unfold Safe at safe
  exact frame x (by omega) (by rintro rfl; cases l <;> exact absurd safe (by decide))

/-- The first descent, both reply paths and the insertion use the
same oracle. Only the actual HASH calls consume blocks. -/
theorem first_saved (h : Hash) (init : Initial l r u s) :
    ∃ t z, Run h s z (blocks l) ∧ Landed h l u s t ∧ Saved l (firstAnswer l h u) t z := by
  obtain ⟨t,path,out⟩ := descend h init
  obtain ⟨z,_,walk,_,saved⟩ := out.save init
  exact ⟨t,z,path.trans (.steps walk),out,saved⟩

open Uniform2752.Digest (Place)
variable {p : Place} {A : Word → Prop} {old decoded : MachineState} {n b : Nat}
  {L : MachineState → Prop} {I : MachineState → Nat → Prop} {price leafPrice : Nat}

def AfterSave (h : Hash) (l : Layer) (s : MachineState) (L : MachineState → Prop)
    (price : Nat) (I : MachineState → Nat → Prop) (z : MachineState) (k : Nat) :=
  (k = price ∧ ∃ u v t, L u ∧ Initial l s u v ∧ Landed h l u v t ∧
    Saved l (firstAnswer l h u) t z) ∨ I z k

theorem include_save (later : Search h p l (AfterSave h l s L price I)) :
    Search h p l (Rest h l s L price (AfterSave h l s L price I)) := by
  intro t budget first env
  rcases first with ⟨rfl,u,v,loaded,init,out⟩|resume
  · obtain ⟨z,_,step,_,saved⟩ := out.save init
    have initial : AfterSave h l s L budget I z budget :=
      .inl ⟨rfl,u,v,t,loaded,init,out,saved⟩
    have f := saved.transfer
    obtain ⟨w,k,m,walk,lim,g,stop,next⟩ := later z budget initial (f.env env)
    exact ⟨w,0+k,m,Run.trans (.steps step) walk,by omega,
      ⟨g.base.trans f.base,g.saved.trans f.saved,g.count.trans f.count,f.frame.trans g.frame⟩,
      stop,fun x again => .inr (next x again)⟩
  · obtain ⟨w,k,m,walk,lim,tr,stop,next⟩ := later t budget resume env
    exact ⟨w,k,m,walk,lim,tr,stop,fun x again => .inr (next x again)⟩

theorem piece_after_save {budget : Nat} (req : Request A old decoded p n b l s)
    (ok : ∀ x, A x → Safe x) (covers : ∀ x, CountCell x → A x)
    (tab : allCounts (Bitmap.mem old)) (leaves : Leaves h l s L leafPrice)
    (later : Search h p l (AfterSave h l s L price I))
    (fits : leafPrice + blocks l + price + (LowerFrames.offers l).toNat ≤ budget) :
    PaidSign.Piece image h (Report A p l s) s budget :=
  piece req ok covers tab leaves (include_save later) fits

end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
