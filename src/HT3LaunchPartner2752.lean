import HT3LaunchRightStore2752

/-! The first right list has no earlier twin. Resume STEP one with
the left list's start pointer and two zero labels. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

variable {m : Mode} {h : Hash} {seed : BitVec 128} {ra sp : Word} {s t u : MachineState}

structure RightDraw (s v : MachineState) : Prop where
  frame : v.getReg .x4 = addr 256
  mode : v.getReg .x7 = 0
  drawn : v.getReg .x9 = addr 513
  other : v.getReg .x8 = addr 512
  step : v.getReg .x13 = 1
  side : v.getReg .x14 = 1
  cursor : v.getReg .x16 = word s (addr 512) 0
  start : word v (addr 513) 0 = 0x4bbcb8
  sibling : word v (addr 512) 0 = word s (addr 512) 0
  left : label v 0x4bbb50 = 0
  right : label v 0x4bbcb8 = 0
  keep : ∀ p : Word, 0x4bbcd8 ≤ p.toNat → v.getMem p = s.getMem p

private theorem clear {x : BitVec 32} (zero : x.toNat = 0) : x.zeroExtend 64 = 0 := by
  have eq : x = 0 := BitVec.eq_of_toNat_eq zero
  rw [eq]
  rfl

structure PairKept (s t : MachineState) : Prop where
  regs : ∀ r ∈ FirstEntry.persistent, t.getReg r = s.getReg r
  mem : ∀ p : Word, 0x94008 ≤ p.toNat → p.toNat < 0x96018 → t.getMem p = s.getMem p

theorem Loaded.right_draw_full (r : Loaded m h seed ra sp s) :
    ∃ v k, Runs m h s v (86+k) (233+k) 1 ∧ k ≤ 14 ∧
      v.pc = loc (seek m) 24 ∧ RightDraw s v ∧ PairKept s v := by
  obtain ⟨u,path,e,t,_,tip,_,a,parsed,_,entry⟩ := r.right_entry
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rec₁,par⟩ := r.trace
  have mode : u.getReg .x7 = 0 := (entry.kept _ (by decide)).trans
    ((parsed.regs _ (by decide)).trans ((tip.kept.regs _ (by decide)).trans par.mode))
  have twins : CodeAt m.image (seek m + 0x238) TopTwins.code := by
    cases m with
    | keygen => exact TopTwins.keygen
    | sign => exact TopTwins.signerLegacy
  have code : CodeAt m.image (seek m) TopSeek.code := by
    cases m with
    | keygen => exact TopSeek.keygen
    | sign => exact TopSeek.signer
  have ready : TopTwins.Layout u 0 := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> simp only [e.cursor,e.slot,e.frame] <;> decide
  obtain ⟨x,k,run,cost,out⟩ := ready.run twins e.pc
  have here : x.pc = loc (seek m) 18 := by
    rw [out.pc,TopTwins.target,mode,if_pos rfl]
    cases m <;> rfl
  have node := (out.regs .x4 (by decide)).trans e.frame
  obtain ⟨z,scan,_,rest⟩ := out.scan
  have no (p : Word) : z.getMem p = u.getMem p := by
    rcases scan with ⟨_,_,same⟩ | ⟨i,hi,_⟩
    · exact same p
    · omega
  have keep (p : Word) (ne : p ≠ addr 513) : x.getMem p = u.getMem p :=
    (rest p (by rw [e.frame]; exact ne)).trans (no p)
  have back (p : Word) (ne : p ≠ addr 513)
      (low : 0x2060 ≤ p.toNat) (far : p.toNat < 0x4bbcb8 ∨ 0x4bbcd8 ≤ p.toNat) :
      x.getMem p = s.getMem p := (keep p ne).trans (e.keep p (.inr low) far)
  have parent : field x 20 = addr 256 := by
    rw [field,node,word,back _ (by decide) (by decide) (by decide)]
    have q := tip.parent
    rw [TopHash.parent,tip.frame,MachineState.getMem,tip.kept.mem] at q
    exact q
  obtain ⟨v,next,dest,kept,frame,draw,other,step,side,cursor⟩ := resume code here
    (by rw [node]; unfold Span; decide) (by rw [parent]; unfold Span; decide)
    (by rw [node]; unfold Span; decide)
  have st : word x (field x 20) 24 = 1 := by
    rw [parent,word,back _ (by decide) (by decide) (by decide)]
    exact par.step
  have sib : x.getReg .x4 ^^^ 64 = addr 512 := by rw [node]; rfl
  have same (p : Word) : v.getMem p = x.getMem p := congrFun kept.mem p
  have old := out.start
  rw [e.frame] at old
  rw [sib,first_eq,word,back _ (by decide) (by decide) (by decide)] at cursor
  rw [st] at step side
  refine ⟨v,_,LeafAll.join path (LeafAll.steps (run.trans next)),by omega,dest,
    ⟨frame.trans parent,?_,draw.trans node,other.trans sib,step,side,cursor,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact (kept.regs _ (by decide)).trans ((out.regs _ (by decide)).trans mode)
  · rw [← first_eq,first,same,old,e.keep _ (by decide) (by decide)]
    have q := tip.start
    rw [TopHash.start,tip.frame,MachineState.getMem,tip.kept.mem] at q
    exact q
  · rw [word,word,same,back _ (by decide) (by decide) (by decide)]
  · rw [label,word,same,back _ (by decide) (by decide) (by decide),
      par.keep _ (by decide) (by decide)]
    exact clear rec₁.label
  · rw [label,word,same,keep _ (by decide)]
    exact clear e.label
  · intro p hp
    exact (same p).trans (back p (by rintro rfl; exact absurd hp (by decide)) (by omega) (.inr hp))

  · intro reg hr
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (kept.regs _ (by decide)).trans ((out.regs _ (by decide)).trans
        ((entry.kept _ (by decide)).trans ((parsed.regs _ (by decide)).trans (tip.kept.regs _ (by decide)))))
  · intro p lo hi
    exact (same p).trans (back p (by rintro rfl; exact absurd hi (by decide)) (by omega) (.inl (by omega)))

theorem Loaded.right_draw (r : Loaded m h seed ra sp s) :
    ∃ v k, Runs m h s v (86+k) (233+k) 1 ∧ k ≤ 14 ∧
      v.pc = loc (seek m) 24 ∧ RightDraw s v := by
  obtain ⟨v,k,path,le,pc,d,_⟩ := r.right_draw_full
  exact ⟨v,k,path,le,pc,d⟩

#print axioms Loaded.right_draw
#print axioms Loaded.right_draw_full
end Alias29.U2752.HT3.Launch
