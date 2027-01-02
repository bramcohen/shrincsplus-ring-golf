import HT3LaunchGroupFour2752

/-! Keep an earlier word even if it lies above the parent slot of a
four-tip group. Check the seven individual destinations against that word. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s u v : MachineState}
  {j p : Nat} {w : List Word} {l r d q : Word}

def outsideRecord (q d : Word) : Prop := q.toNat < d.toNat ∨ d.toNat + 32 ≤ q.toNat

private theorem above_frame (hi : 0xb2010 ≤ q.toNat) (bounds : 2 ≤ j ∧ j < 824) :
    q ≠ addr j ∧ q ≠ addr j+24 := by
  have small := (frame_bounds (j := j) (le_trans (by decide) bounds.1) bounds.2).2
  constructor
  · intro eq; rw [eq] at hi; omega
  · intro eq
    have n : (24 : Word).toNat = 24 := rfl
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at hi
    omega

theorem Tip.other_record (b : Tip m h s u v w j d) (hi : 0xb2010 ≤ q.toNat)
    (sep : outsideRecord q d) : v.getMem q = u.getMem q := by
  obtain ⟨_,_,saved,_,out⟩ := b.trace
  obtain ⟨_,scan,_,mem⟩ := out.scan
  refine (mem q (by rw [saved.frame]; exact (above_frame hi b.bounds).1)).trans ?_
  rcases scan with ⟨_,_,same⟩ | ⟨_,bad,_⟩
  · exact (same q).trans (saved.keep q (.inr (by omega)) sep)
  · omega

theorem PairRun.other_record (b : PairRun m h s u v w j l r d) (hi : 0xb2010 ≤ q.toNat)
    (left : outsideRecord q l) (right : outsideRecord q r) (dest : outsideRecord q d) :
    v.getMem q = u.getMem q := by
  obtain ⟨_,_,_,_,_,first,_,cross,_,second,_,join⟩ := b.trace
  obtain ⟨base,cur⟩ := above_frame hi b.bounds
  exact (join.keep q base cur (.inr (by omega)) dest).trans
    ((second.other_record hi right).trans ((cross.keep q cur).trans (first.other_record hi left)))

theorem FourRun.other_record {slots : Addresses} (b : FourRun m h s u v w j slots p)
    (hi : 0xb2010 ≤ q.toNat)
    (sep : ∀ d ∈ [slots.first,slots.second,slots.third,slots.fourth,
      slots.left,slots.right,slots.parent], outsideRecord q d) : v.getMem q = u.getMem q := by
  obtain ⟨_,_,_,_,_,_,left,_,cross,_,kept,_,_,right,_,join⟩ := b.trace
  obtain ⟨base,cur⟩ := above_frame hi b.bounds
  refine (join.keep q base cur (.inr (by omega)) (sep _ ?_)).trans
    ((right.other_record hi (sep _ ?_) (sep _ ?_) (sep _ ?_)).trans
      ((congrFun kept.mem q).trans ((cross.keep q cur).trans
        (left.other_record hi (sep _ ?_) (sep _ ?_) (sep _ ?_)))))
  all_goals simp

#print axioms Tip.other_record
#print axioms PairRun.other_record
#print axioms FourRun.other_record
end Alias29.U2752.HT3.Launch.Group
