import TopBatchInternal2752

/-! The filter can consume an empty output or the one old record just
reused. Its TWIN flag is read from the original list, before COMPLETE
and the pointer writes. -/

namespace Alias29.U2752.TopBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopCombine
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000

variable {im : Image} {b : Word} {s t u : MachineState}
variable {f a r d m n i j k : Nat} {xs : Items}

def singleton (s : MachineState) (a k : Nat) : Items :=
  [(a+32*k, TopBatch.read s (a+32*k+28))]

structure Buffer (s t : MachineState) (f a r d : Nat) (xs : Items) : Prop where
  regs : RegsPreserved scratch s t
  mode : t.getReg .x7 = 2
  complete : TopBatch.read t (f+44) = a+32*r
  out : TopBatch.read t (f+48) = d
  used : TopBatch.read t (f+52) = d+4*xs.length
  data : Listed t d d xs
  size : xs.length ≤ 1
  words : ∀ q, TopBatch.Valid q → q ≠ f+44 → q ≠ f+52 → q ≠ d →
    TopBatch.read t q = TopBatch.read s q

theorem empty_buffer (h : Internal s f a r d) (e : Kept (completed s f) t)
    (mode : t.getReg .x7 = 2) : Buffer s t f a r d [] :=
  ⟨e.regs,mode,h.complete e,h.outWord e,h.usedWord e,trivial,by decide,
    fun q v ne _ _ => unchanged h e q v ne⟩

private theorem truncate (x : Nat) : (w x).truncate 32 = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp [w]

theorem reused_buffer (h : Internal s f a r d) (look : Lookup s u f a r m n i j)
    (hk : k < r) (regs : RegsPreserved [.x8,.x9,.x13] u t)
    (saved : Saved u t (slot u k)) :
    Buffer s t f a r d (singleton s a k) := by
  have sep := h.apart
  have space := h.bound
  have room := h.room.2
  have aligned := h.align
  have mem : t.mem = (put (put u d (a+32*k)) (f+52) (d+4)).mem := by
    rw [saved.mem, inserted, slot, look.start, h.ptr look.keep, h.cursor look.keep,
      show w f + 52 = w (f+52) from bv_ofNat_add _ _,
      show w d + 4 = w (d+4) from bv_ofNat_add _ _,
      show w a + BitVec.ofNat 64 (32*k) = w (a+32*k) from bv_ofNat_add _ _,
      truncate,truncate]
    rfl
  have ok := h.frame.valid (k := 52) (by decide) (by decide)
  have same (q : Nat) (v : TopBatch.Valid q) (ne : q ≠ f+52) (apart : q ≠ d) :
      TopBatch.read t q = TopBatch.read u q :=
    (read_congr mem q).trans ((read_other _ _ ok v ne.symm).trans
      (read_other _ _ h.room v apart.symm))
  have words (q : Nat) (v : TopBatch.Valid q) (ne44 : q ≠ f+44) (ne52 : q ≠ f+52)
      (apart : q ≠ d) : TopBatch.read t q = TopBatch.read s q :=
    (same q v ne52 apart).trans (unchanged h look.keep q v ne44)
  have flag : TopBatch.Valid (a+32*k+28) := ⟨by omega,by omega⟩
  refine ⟨look.keep.regs.trans regs (fun _ e => e) (by decide),
    (regs _ (by decide)).trans look.mode,
    (same _ (h.frame.valid (k := 44) (by decide) (by decide)) (by omega) (by omega)).trans
      (h.complete look.keep),
    (same _ (h.frame.valid (k := 48) (by decide) (by decide)) (by omega) (by omega)).trans
      (h.outWord look.keep),
    (read_congr mem _).trans (read_same _ _ (v := d+4) (by omega)),
    ?_,by simp [singleton],words⟩
  exact ⟨(read_congr mem d).trans ((read_other _ _ ok h.room (by omega)).trans
    (read_same _ _ (v := a+32*k) (by omega))),flag,by omega,words _ flag (by omega) (by omega) (by omega),trivial⟩

def changed : List Reg := scratch ++ [.x4,.x14,.x15]

structure Returned (b : Word) (s t : MachineState) (f a r d : Nat) (xs : Items) : Prop where
  pc : t.pc = (if w (f-64) = s.getReg .x6 then loc b 318 else seek (loc b 300))
  cursor : t.getReg .x4 = w (f-64)
  mode : t.getReg .x7 = (if w (f-64) = s.getReg .x6 then 2 else 1)
  regs : RegsPreserved changed s t
  complete : TopBatch.read t (f+44) = a+32*r
  used : TopBatch.read t (f+52) = d+4*(survivors xs).length
  data : Output t d (survivors xs)
  words : ∀ q, TopBatch.Valid q → q ≠ f+44 → q ≠ f+52 → q ≠ d →
    TopBatch.read t q = TopBatch.read s q

def filterCost (s : MachineState) (f : Nat) (xs : Items) :=
  4 + price xs + endCost f (s.getReg .x6)

theorem filter_bound (s : MachineState) (f : Nat) (size : xs.length ≤ 1) :
    filterCost s f xs ≤ 18 := by
  have := survivors_length xs
  unfold filterCost price endCost
  split <;> omega

theorem return_buffer (c : BatchImage im b) (pc : u.pc = loc b 351)
    (h : Internal s f a r d) (buf : Buffer s u f a r d xs) :
    ∃ t, Steps im u (filterCost s f xs) (filterCost s f xs) t ∧ Returned b s t f a r d xs := by
  have x4 := buf.regs .x4 (by decide)
  have x6 := buf.regs .x6 (by decide)
  have ne : u.getReg .x4 ≠ u.getReg .x6 := by rw [x4,x6]; exact h.nonroot
  have space := h.bound
  have sep := h.apart
  have room := h.room.2
  have size := buf.size
  obtain ⟨t,run,done⟩ :=
    filter_run c.batch (pc.trans (filterPC _).symm) ne (x4.trans h.frame.ptr)
      h.lo h.frame.aligned (by omega) buf.out h.room.1 buf.data buf.used (by omega)
  rw [x6] at run
  refine ⟨t,run,?_,done.cursor,?_,buf.regs.trans done.regs (by decide) (by decide),
    (done.words _ (h.frame.valid (k := 44) (by decide) (by decide)) (by omega) (by omega)).trans
      buf.complete, done.used, done.data, ?_⟩
  · rw [done.pc,x6,combinePC]
  · rw [done.mode,x6,buf.mode]
  · intro q valid n44 n52 away
    have := survivors_length xs
    have := valid.1
    have := h.room.1
    exact (done.words q valid n52 (by omega)).trans (buf.words q valid n44 n52 away)

end Alias29.U2752.TopBatch
