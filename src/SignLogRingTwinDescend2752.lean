import SignLogRingTwinRow2752

/-! A common value at every requested serial that is in range.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

open LogCharge (allowance siblingTag guardTag)
variable {a : Word}

theorem Selected.move (sel : Selected d j s a) (hj : j ≤ 45) (f : Frame s t) :
    Selected d j t a := by
  have ok : Safe (addr j) := by
    right; right; right; left
    simp only [addr,w,BitVec.toNat_ofNat]
    omega
  have guard : t.getByte 5166 = s.getByte 5166 := by
    change extractByte (t.getMem 5160) 6 = extractByte (s.getMem 5160) 6
    rw [f 5160 (by decide)]
  unfold Selected
  rw [f.degree_eq hj,siblingTag,guardTag,f _ ok,guard]
  exact sel

theorem Selected.large (sel : Selected d j s a) (hj : j ≤ 45) : 4192 ≤ a.toNat := by
  rcases sel with ⟨_,_,_,_,⟨_,p⟩|⟨_,_,p⟩⟩
  · apply p.large
    simp only [Room,slot,w,BitVec.toNat_ofNat]
    omega
  · exact p.large (by unfold Room; decide)

structure Descended (h : Hash) (d k : ℕ) (s t u v : MachineState) : Prop where
  left : Charge h s u (blocks s d k) (allowance k (blocks s d k))
  right : Charge h t v (blocks s d k) (allowance k (blocks s d k))
  pc : u.pc = RingRows.pc 218
  other : v.pc = RingRows.pc 218
  l : Start d 1 u
  r : Start d 1 v
  frame : Frame s u
  frame' : Frame t v
  common : Common u v
  keep : Retain s t u v
  data : BufferEq (w (buffer 2)) (width d 2) u v
  hit : ∀ j, 2 ≤ j → j ≤ k+1 → ∀ a, Selected d j s a → Agree u v a

theorem descend (h : Hash) (k : ℕ) (hk : k ≤ 44) (l : Start d (k+1) s) (r : Start d (k+1) t)
    (x : s.pc = if 2 ≤ k+1 then pc 63 else pc 218)
    (y : t.pc = if 2 ≤ k+1 then pc 63 else pc 218)
    (eq : Common s t) (ready : ReadyPair d (k+1) s t) :
    ∃ u v, Descended h d k s t u v := by
  induction k generalizing s t with
  | zero =>
    rw [if_neg (by decide)] at x y
    exact ⟨s,t,empty_charge h s,empty_charge h t,x,y,l,r,fun _ _ => rfl,fun _ _ => rfl,
      eq,fun _ _ e => e,(ready (by decide)).2,fun j hj lt => False.elim (by omega)⟩
  | succ k ih =>
    rw [if_pos (by omega)] at x y
    obtain ⟨u,v,first⟩ := row h l r x y eq ready (by omega)
    obtain ⟨p,q,last⟩ := ih (by omega) first.l first.r first.pc first.other first.common first.ready
    have left := first.left.trans last.left
    have right := first.right.trans last.right
    rw [first.frame.blocks_eq k (by omega)] at left right
    refine ⟨p,q,?_,?_,last.pc,last.other,last.l,last.r,first.frame.trans last.frame,
      first.frame'.trans last.frame',last.common,first.keep.trans last.keep,last.data,?_⟩
    · rw [blocks]
      exact left.weaken (by unfold allowance; rw [show k+1+1 = k+2 by rfl]; omega)
    · rw [blocks]
      exact right.weaken (by unfold allowance; rw [show k+1+1 = k+2 by rfl]; omega)
    · intro j hj le z sel
      by_cases top : j = k+1+1
      · subst j
        exact last.keep z (sel.large (by omega)) (first.hit z sel)
      · exact last.hit j hj (by omega) z (sel.move (by omega) first.frame)

#print axioms Selected.move
#print axioms Selected.large
#print axioms descend
end Alias29.U2752.Signer.Scan.RingRows.Twin
