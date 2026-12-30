import R9aDeepSwap2752
import SignLogRingTwinSearch2752
import R9aOwner2752

/-! See R9aDeep2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.RingRows.Twin.Cross
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

open LogCharge (allowance)
open Alias29.U2752.SignerLog.Scan.TargetStages (SameLabels)

structure Down (h : Hash) (d k : ℕ) (s t u v : MachineState) : Prop where
  left : Charge h s u (blocks s d k) (allowance k (blocks s d k))
  right : Charge h t v (blocks s d k) (allowance k (blocks s d k))
  pc : u.pc = RingRows.pc 218
  other : v.pc = RingRows.pc 218
  l : Start d 1 u
  r : Start d 1 v
  frame : Frame s u
  frame' : Frame t v
  common : Fixed u v
  keep : HighKeep s t u v
  data : BufferEq (w (buffer 2)) (width d 2) u v
  bounded : RowInput d (k+1) s → RangeResult s u k
  bounded' : RowInput d (k+1) t → RangeResult t v k

theorem toLabels (h : Hash) (k : ℕ) (hk : k ≤ 44) (l : Start d (k+1) s) (r : Start d (k+1) t)
    (x : s.pc = if 2 ≤ k+1 then pc 63 else pc 218)
    (y : t.pc = if 2 ≤ k+1 then pc 63 else pc 218)
    (eq : Fixed s t) (ready : ReadyPair d (k+1) s t) :
    ∃ u v, Down h d k s t u v := by
  induction k generalizing s t with
  | zero =>
    rw [if_neg (by decide)] at x y
    exact ⟨s,t,empty_charge h s,empty_charge h t,x,y,l,r,fun _ _ => rfl,fun _ _ => rfl,
      eq,fun _ _ e => e,(ready (by decide)).2,(fun _ => rangeZero s),(fun _ => rangeZero t)⟩
  | succ k ih =>
    rw [if_pos (by omega)] at x y
    obtain ⟨u,v,first⟩ := oneRow h l r x y eq ready (by omega)
    obtain ⟨p,q,last⟩ := ih (by omega) first.l first.r first.pc first.other first.common first.ready
    have left := first.left.trans last.left
    have right := first.right.trans last.right
    rw [first.frame.blocks_eq k (by omega)] at left right
    refine ⟨p,q,?_,?_,last.pc,last.other,last.l,last.r,first.frame.trans last.frame,
      first.frame'.trans last.frame',last.common,first.keep.trans last.keep,last.data,?_,?_⟩
    · rw [blocks]
      exact left.weaken (by unfold allowance;omega)
    · rw [blocks]
      exact right.weaken (by unfold allowance;omega)
    · intro input
      have row := first.bounded (by omega) input
      exact rangeSucc hk row (last.bounded
        ⟨input.ok.move first.frame,input.last.move first.frame,fun _ => row.radix⟩)
    · intro input
      have row := first.bounded' (by omega) input
      exact rangeSucc hk row (last.bounded'
        ⟨input.ok.move first.frame',input.last.move first.frame',fun _ => row.radix⟩)

theorem deepRows (h : Hash) (l : Start d 45 s) (r : Start d 45 t)
    (x : s.pc = pc 63) (y : t.pc = pc 63) (eq : Fixed s t) :
    ∃ u v, Down h d 44 s t u v :=
  toLabels h 44 (by decide) l r x y eq (fun ne => False.elim (ne rfl))

theorem Down.copied {h : Hash} {x y : MachineState} (rows : Down h d 44 s t u v)
    (l : Row2.Output u x d) (r : Row2.Output v y d) :
    SameLabels d x y := by
  intro i hi k lane
  unfold Agree
  rw [r.label i hi k lane,l.label i hi k lane,label_source rows.r,label_source rows.l]
  exact rows.data i (by rw [label_width rows.l.hi];exact hi) _ (offset _ lane)

#print axioms toLabels
#print axioms deepRows
#print axioms Down.copied
end Alias29.U2752.Signer.Scan.RingRows.Twin.Cross
end
