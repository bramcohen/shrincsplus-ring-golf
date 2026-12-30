import SignLogHeapRange2752
import SignLogHeapReady2752
import SignLogHeadSeek2752
import SignLowerTipIndex

/-! See docs/reduction/SignLogHeadSeek2752.md. -/
namespace Alias29.U2752.LogHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.PathWindow (slice slice_at slice_run Quiet)
open LowerFrames (choose w count addr base cut header leaf origin seekPC joins tipPC)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

open TopSeek (loc Span root full word_eq_getWord32 seekCost)

variable {s t : MachineState} {l : Layer} {j : Nat}

/-- The leftmost nonroot frames, including the last one. The deeper
HT1 has one extra join and reaches the first of its deep tips. -/
private def Spine (l : Layer) (j : Nat) : Prop :=
  2 ≤ j ∧ j < count l ∧ Span (addr j) 64 ∧ addr j ≠ 0x92040 ∧
  ((if j < count l / 2 then (w j <<< (7 : Nat)) + 0x92000 else 0).truncate 32).zeroExtend 64 =
    (if j = cut l then 0 else addr (2*j)) ∧ addr (2*j) ≠ 0

private theorem spine (l : Layer) (d : Nat) (bound : d ≤ joins l) :
    Spine l (2^(d+1)) ∧ (2^(d+1) = cut l ↔ d = joins l) := by
  have h : joins l ≤ 9 := by cases l <;> decide
  have check : ∀ i : Fin 10, i.val ≤ joins l →
      Spine l (2^(i.val+1)) ∧ (2^(i.val+1) = cut l ↔ i.val = joins l) := by
    unfold Spine Span
    cases l <;> decide +kernel
  exact check ⟨d,by omega⟩ bound

private theorem visit (ready : Ready l s t) (hp : t.pc = seekPC l)
    (ptr : t.getReg .x4 = addr j) (ok : Spine l j) :
    ∃ u, Steps (Seek.block l) t 6 6 u ∧ u.pc = loc (seekPC l) (if j = cut l then 65 else 6) ∧
      u.getReg .x4 = addr j ∧ TopSeek.Kept t u := by
  obtain ⟨lo,hi,span,away,child,pos⟩ := ok
  have f := ready.read j (by omega) hi
  have rd (off : Nat) : TopSeek.field t off =
      (t.getWord32 (addr j + w off)).zeroExtend 64 := by
    rw [TopSeek.field,ptr,word_eq_getWord32 span.1]
  have nr : root t = false := by
    rw [root,ptr,ready.root]
    exact beq_eq_false_iff_ne.mpr away
  have nf : full t = false := by
    rw [full,rd,rd]
    change (!((t.getWord32 (addr j + 4)).zeroExtend 64).ult
      ((t.getWord32 (addr j + 8)).zeroExtend 64)) = false
    rw [f.finish,f.limit,room lo hi]
    rfl
  have lf : TopSeek.field t 16 = if j = cut l then 0 else addr (2*j) := by
    rw [rd]
    change (t.getWord32 (addr j + 16)).zeroExtend 64 = _
    rw [f.left,child]
  have dest : LowerSeek.seekPC (seekPC l) t = if j = cut l then 65 else 6 := by
    by_cases last : j = cut l <;> simp [LowerSeek.seekPC,nr,nf,TopSeek.tip,lf,last]
    exact pos
  obtain ⟨a,run,here,frame,keep⟩ := Seek.visit l hp (ptr.symm ▸ span)
  rw [dest] at here
  simp only [seekCost,nr,nf,Bool.false_eq_true,if_false] at run
  exact ⟨a,run,here,frame.trans ptr,keep⟩

private theorem descend (ready : Ready l s t) (hp : t.pc = seekPC l)
    (ptr : t.getReg .x4 = addr j) (ok : Spine l j) (inner : j ≠ cut l) :
    ∃ u, Steps (Seek.block l) t 18 18 u ∧ u.pc = seekPC l ∧ u.getReg .x4 = addr (2*j) ∧ TopSeek.Kept t u := by
  obtain ⟨a,run,here,frame,keep⟩ := visit ready hp ptr ok
  rw [if_neg inner] at here
  have next := ready.keep keep
  obtain ⟨lo,hi,span,_,child,_⟩ := ok
  have f := next.read j (by omega) hi
  obtain ⟨u,join,pc,pos,same⟩ := (Seek.shared l).first_child here frame next.batch span
    f.left f.step f.cur
  rw [child,if_neg inner] at pos
  exact ⟨_,run.trans join,pc,pos,keep.trans same⟩

private theorem follow (ready : Ready l s t) (hp : t.pc = seekPC l)
    (ptr : t.getReg .x4 = addr 2) (d : Nat) (bound : d ≤ joins l) :
    ∃ u, Steps (Seek.block l) t (18*d) (18*d) u ∧ u.pc = seekPC l ∧
      u.getReg .x4 = addr (2^(d+1)) ∧ TopSeek.Kept t u := by
  induction d with
  | zero => exact ⟨t,.refl _,hp,ptr,.refl _ _,rfl⟩
  | succ d ih =>
    obtain ⟨a,run,pc,frame,keep⟩ := ih (by omega)
    obtain ⟨ok,eq⟩ := spine l d (by omega)
    obtain ⟨u,step,here,pos,same⟩ := descend (ready.keep keep) pc frame ok (by omega)
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_succ]
    exact ⟨u,run.trans step,here,pos,keep.trans same⟩

theorem to_tip (ready : Ready l s t) (hp : t.pc = seekPC l) (ptr : t.getReg .x4 = addr 2) :
    ∃ u, Steps (Seek.block l) t (18*joins l + 6) (18*joins l + 6) u ∧ u.pc = tipPC l ∧
      u.getReg .x4 = addr (cut l) ∧ TopSeek.Kept t u := by
  obtain ⟨a,run,pc,frame,keep⟩ := follow ready hp ptr (joins l) le_rfl
  obtain ⟨ok,eq⟩ := spine l (joins l) le_rfl
  obtain ⟨u,step,here,pos,same⟩ := visit (ready.keep keep) pc frame ok
  rw [if_pos (eq.mpr rfl)] at here
  rw [eq.mpr rfl] at pos
  exact ⟨u,run.trans step,here,pos,keep.trans same⟩

/-- The first tip has zero entries and points at the first three
24-byte records produced by the leaf routine. -/
structure First (l : Layer) (s t : MachineState) : Prop extends Ready l s t where
  pc : t.pc = tipPC l
  frame : t.getReg .x4 = addr (cut l)
  triple : t.getWord32 (t.getReg .x4 + 40) = 0x80000
  header : t.getMem (t.getReg .x4 + 32) = choose l 0x100 0x1100 0x2100
  empty : t.getWord32 (t.getReg .x4 + 4) = t.getWord32 (t.getReg .x4 + 0)
  contents : ∀ i : Nat, i < 9 →
    t.getMem (0x80000 + w (8*i)) = s.getMem (0x80000 + w (8*i))

private theorem first_leaf (l : Layer) : leaf l (cut l) (origin l (cut l)) = 0#64 := by
  have lo : count l / 2 ≤ cut l := by cases l <;> decide
  have hi : cut l < count l := by cases l <;> decide
  rw [LowerFrames.leaf_index lo hi,LowerFrames.leafIndex,if_neg (Nat.lt_irrefl _),Nat.sub_self]

theorem first (ready : Ready l s t) (hp : t.pc = tipPC l) (ptr : t.getReg .x4 = addr (cut l)) :
    First l s t := by
  have f := ready.read (cut l) (by cases l <;> decide) (by cases l <;> decide)
  have tip : count l / 2 ≤ cut l := by cases l <;> decide
  refine ⟨ready,hp,ptr,?_,?_,?_,?_⟩
  · rw [ptr,f.triple tip,first_leaf]
    rfl
  · rw [ptr,f.header,header,if_neg (Nat.not_lt.mpr tip),first_leaf]
    cases l <;> rfl
  · rw [ptr,f.finish,f.start]
  · intro i hi
    have bound : (0x80000 + w (8*i)).toNat = 0x80000 + 8*i := by
      rw [BitVec.toNat_add,show (0x80000 : Word).toNat = 0x80000 by rfl,
        bv_ofNat_toNat_of_lt (by omega)]
      omega
    apply ready.mem
    · intro eq
      rw [eq,show (0x2008 : Word).toNat = 0x2008 by rfl] at bound
      omega
    · intro eq
      rw [eq,show (0xb2010 : Word).toNat = 0xb2010 by rfl] at bound
      omega
    · left
      unfold base
      omega

theorem Exit.descend (exit : Exit l s t) :
    ∃ u, Steps (Seek.block l) t 13 13 u ∧ u.pc = seekPC l ∧ u.getReg .x4 = 0x92080 ∧
      TopSeek.Kept t u ∧ Indexed l s u := by
  have f := exit.heap.read 1 le_rfl (by cases l <;> decide)
  have left : t.getWord32 (0x92040 + 16) = 0x92080 := by
    have h := f.left
    rw [if_pos (by cases l <;> decide)] at h
    exact h
  obtain ⟨u,step,pc,frame,keep⟩ := (Seek.shared l).initial_root exit.pc exit.root exit.start
    exit.batch (by unfold Span; decide) left f.step f.cur
  exact ⟨u,step,pc,frame,keep,exit.heap.congr keep.mem⟩

theorem first_run {im : Image} {pred : MachineState → Prop}
    (code : CodeAt im (seekPC l) (Seek.words l))
    (clear : ∀ v : MachineState, (seekPC l).toNat ≤ v.pc.toNat →
      v.pc.toNat < (seekPC l).toNat + 4 * (Seek.words l).length → ¬ pred v)
    {u : MachineState} (port : SignerLog.Scan.PathWindow.Ports l s t) (exit : Exit l t u) :
    ∃ v, Steps im u (13 + (18 * joins l + 6)) (13 + (18 * joins l + 6)) v ∧
      Quiet im pred u v (13 + (18 * joins l + 6)) ∧ First l s v ∧ v.mem = u.mem := by
  obtain ⟨a,start,pc,ptr,keep,_⟩ := exit.descend
  have ready := (prepare port exit).keep keep
  obtain ⟨v,tail,tip,pos,same⟩ := to_tip ready pc ptr
  obtain ⟨steps,q⟩ := slice_run code clear (start.trans tail)
  exact ⟨v,steps,q,first (ready.keep same) tip pos,same.mem.trans keep.mem⟩

end Alias29.U2752.LogHeap
