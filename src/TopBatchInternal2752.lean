import TopBatchSearch2752

/-! A second-pass full internal list writes COMPLETE, loads its two
child lists and opens a lookup only on equal labels. -/

namespace Alias29.U2752.TopBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopCombine
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000

variable {im : Image} {b : Word} {s t u : MachineState} {f a r d m n i j : Nat}

/-- The old slots are in [START, END). OUT and USED coincide on
entry. The next output pointer is writable. -/
structure Internal (s : MachineState) (f a r d : Nat) : Prop where
  frame : Meta s f
  nonroot : s.getReg .x4 ≠ s.getReg .x6
  branch : TopBatch.read s (f+16) ≠ 0
  lo : 64 ≤ f
  start : TopBatch.read s f = a
  last : TopBatch.read s (f+4) = a+32*r
  out : TopBatch.read s (f+48) = d
  used : TopBatch.read s (f+52) = d
  apart : f+64 ≤ a
  align : a%4 = 0
  bound : a+32*r ≤ d
  room : TopBatch.Valid d

theorem word_read (s : MachineState) (q : Nat) :
    TopCombine.read s (w q) = w (TopBatch.read s q) := by
  apply BitVec.eq_of_toNat_eq
  simp [TopCombine.read, TopBatch.read, w]

theorem unchanged (h : Internal s f a r d) (same : Kept (completed s f) t)
    (q : Nat) (ok : TopBatch.Valid q) (away : q ≠ f+44) :
    TopBatch.read t q = TopBatch.read s q :=
  (read_congr same.mem q).trans
    (read_other s _ (h.frame.valid (k := 44) (by decide) (by decide)) ok away.symm)

theorem Internal.ptr (h : Internal s f a r d) (same : Kept (completed s f) t) :
    t.getReg .x4 = w f := (same.regs _ (by decide)).trans h.frame.ptr

theorem Internal.ne (h : Internal s f a r d) (same : Kept (completed s f) t) :
    t.getReg .x4 ≠ t.getReg .x6 := by
  rw [same.regs .x4 (by decide), same.regs .x6 (by decide)]
  exact h.nonroot

theorem Internal.frameSpan (h : Internal s f a r d) (same : Kept (completed s f) t) :
    span (t.getReg .x4) 64 := by
  have := h.room.2
  have := h.apart
  have := h.bound
  rw [h.ptr same, span, small (by omega)]
  exact ⟨h.frame.aligned, by unfold MEMORY_BYTES; omega⟩

theorem Internal.outWord (h : Internal s f a r d) (same : Kept (completed s f) t) :
    TopBatch.read t (f+48) = d :=
  (unchanged h same _ (h.frame.valid (by decide) (by decide)) (by omega)).trans h.out

theorem Internal.usedWord (h : Internal s f a r d) (same : Kept (completed s f) t) :
    TopBatch.read t (f+52) = d :=
  (unchanged h same _ (h.frame.valid (by decide) (by decide)) (by omega)).trans h.used

theorem Internal.complete (h : Internal s f a r d) (same : Kept (completed s f) t) :
    TopBatch.read t (f+44) = a+32*r :=
  (read_congr same.mem _).trans
    ((read_same s _ (v := TopBatch.read s (f+4)) (s.getWord32 _).isLt).trans h.last)

theorem Internal.cursor (h : Internal s f a r d) (same : Kept (completed s f) t) :
    TopCombine.used t = w d := by
  rw [TopCombine.used, h.ptr same, show w f + 52 = w (f+52) from bv_ofNat_add _ _,
    word_read, h.usedWord same]

theorem Internal.writable (h : Internal s f a r d) (same : Kept (completed s f) t) :
    Room t := by
  have align := h.room.1
  have upper := h.room.2
  have sep := h.apart
  have lim := h.bound
  refine ⟨h.frameSpan same, ?_, ?_⟩
  · rw [h.cursor same, span, small (by omega), MEMORY_BYTES]; exact h.room
  · rw [h.cursor same, h.ptr same, small (by omega), small (by omega)]
    omega

structure Lookup (s t : MachineState) (f a r m n i j : Nat) : Prop where
  keep : Kept (completed s f) t
  pair : Pair (completed s f) t m n i j
  mode : t.getReg .x7 = 2
  start : t.getReg .x8 = w a
  last : t.getReg .x9 = w (a + 32*r)

theorem begin_internal (c : BatchImage im b) (pc : s.pc = loc b 300)
    (mode : s.getReg .x7 ≠ 0) (h : Internal s f a r d) (kids : Lists (prepared (completed s f)) m n) :
    ∃ t k, Steps im s k k t ∧ k ≤ (8*n+6)*m+13 ∧
      ((NoRows (prepared (completed s f)) m n ∧ k = (8*n+6)*m+10 ∧
        t.pc = loc b 351 ∧ Kept (completed s f) t ∧ t.getReg .x7 = 2) ∨
       ∃ i j, Lookup s t f a r m n i j ∧ k = 12+pairCost n i j ∧ t.pc = loc b 335) := by
  obtain ⟨u,save,here,_,regs,mem,_⟩ := finish_list c.batch pc mode h.frame
  rw [if_neg h.branch] at here
  have same : Kept (completed s f) u := by
    refine ⟨?_,mem⟩
    intro q hq
    exact regs q (fun e => hq ((by decide : ∀ x ∈ ([Reg.x8] : List Reg), x ∈ scratch) _ e))
  have grid : Children (completed s f) m n :=
    ⟨h.frameSpan (t := completed s f) ⟨.refl _ _,rfl⟩,kids⟩
  obtain ⟨v,k,walk,bound,keep,flag,done⟩ := combine_search c here same grid
  rcases done with ⟨none,cost,exit⟩ | ⟨i,j,pair,cost,exit⟩
  · exact ⟨v,_,save.trans walk,by omega,.inl ⟨none,by omega,exit,keep,flag⟩⟩
  · obtain ⟨t,more,next,st,left,right⟩ :=
      old_start c.combine exit (h.ne keep) (h.frameSpan keep)
    have readStart : TopBatch.read v f = a :=
      (unchanged h keep _ (h.frame.valid (k := 0) (by decide) (by decide)) (by omega)).trans h.start
    rw [h.ptr keep, show w f + 0 = w f from BitVec.add_zero _, word_read, readStart] at left
    rw [h.ptr keep, show w f + 44 = w (f+44) from bv_ofNat_add _ _, word_read, h.complete keep] at right
    exact ⟨t,_,(save.trans walk).trans more,by omega,
      .inr ⟨i,j,⟨keep.trans st.toKept,pair.after st.kept (by decide),st.mode.trans flag,left,right⟩,
        by omega,next⟩⟩

end Alias29.U2752.TopBatch
