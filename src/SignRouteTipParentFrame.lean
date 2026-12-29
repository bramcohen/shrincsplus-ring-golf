import SignRouteTipParentDraw

/-! The first parent insertion updates its list, its END word and the
grandparent's STEP/CUR word. The packet, reply and child records can
all be read back when seek resumes. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (addr cut lists seekPC)
open TopSeek (word first field loc)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layer} {r u s t z v y x m w f : MachineState} {h : Hash}
open LowerLeaf.All (Available)

theorem Returned.receipt (out : Returned h l r u m w f) :
    OwnerMatched.Receipt m f (parentAnswer l h u (r.getReg .x11)) := by
  have k := out.draw.regs
  have a := out.inserted.receipt
  refine ⟨⟨⟨(k _ (by decide)).trans a.mode,(k _ (by decide)).trans a.src,
    (k _ (by decide)).trans a.bytes,(k _ (by decide)).trans a.dst,
    (k _ (by decide)).trans a.radix⟩,?_⟩,?_,
    (out.draw.keep _ (by cases l <;> decide)).trans a.tree⟩
  · intro j hj
    exact (out.draw.keep _ (by interval_cases j <;> cases l <;> decide)).trans (a.words j hj)
  · intro j hj
    exact (out.draw.keep _ (by interval_cases j <;> cases l <;> decide)).trans (a.request j hj)

theorem Returned.mem (out : Returned h l r u m w f) (a : PairEntry h l u y x m)
    (d : TwoTips h l r u s t z v y) (q : Word) (away : Away q)
    (par : q ≠ parentPtr l) (gp : q ≠ grand l + 24)
    (gap : q.toNat < (parentSlot l).toNat ∨ (parentSlot l).toNat + 32 ≤ q.toNat) :
    f.getMem q = m.getMem q :=
  (out.draw.keep q gp).trans (out.inserted.mem _ away (by rw [a.ordered.frame]; exact par)
    (by rw [(a.empty d).dest]; exact gap) (fun _ h => by omega))

theorem Returned.fixed (out : Returned h l r u m w f) (a : PairEntry h l u y x m)
    (d : TwoTips h l r u s t z v y) (q : Word) (away : Away q)
    (safe : q.toNat < 0x92000 ∨ (0xb2000 ≤ q.toNat ∧ q.toNat < 0xc0000) ∨
      0x800000 ≤ q.toNat) : f.getMem q = m.getMem q := by
  obtain ⟨lo,hi,_⟩ := parent_span l
  obtain ⟨gap,stop⟩ := first_slots l
  refine out.mem a d _ away ?_ ?_ (by omega)
  all_goals rintro rfl; cases l <;> exact absurd safe (by decide)

theorem Returned.transfer (out : Returned h l r u m w f) (a : PairEntry h l u y x m)
    (d : TwoTips h l r u s t z v y) : Transfer m f := by
  refine ⟨(out.draw.regs _ (by decide)).trans out.inserted.controls.2.1,
    out.fixed a d _ (by unfold Away; decide) (by decide),
    out.fixed a d _ (by unfold Away; decide) (by decide),?_⟩
  intro q safe
  unfold Safe at safe
  exact out.fixed a d _ (by unfold Away; omega) (by omega)

theorem Returned.heap (out : Returned h l r u m w f) (a : PairEntry h l u y x m)
    (d : TwoTips h l r u s t z v y) (q : Word) (lo : 0x92000 ≤ q.toNat)
    (hi : q.toNat < 0xc0000) (left : q ≠ addr (cut l)) (right : q ≠ siblingPtr l)
    (step : q ≠ parentPtr l + 24) (par : q ≠ parentPtr l) (gp : q ≠ grand l + 24) :
    f.getMem q = s.getMem q :=
  (out.mem a d q (.inr (by omega)) par gp (.inl (lt_of_lt_of_le hi (parent_span l).1))).trans
    (a.heap d q lo hi left right step)

theorem Returned.available (out : Returned h l r u m w f) (a : PairEntry h l u y x m)
    (d : TwoTips h l r u s t z v y) : Available l u f := by
  constructor
  · intro i hi j hj
    have max : LowerLeaf.count l ≤ 992 := by cases l <;> decide
    refine (out.fixed a d _ (.inr ?_) (.inl ?_)).trans ((a.available d).triple i hi j hj)
    all_goals rw [LowerLeaf.All.triple_addr (by omega) hj]; omega
  · intro q lo hi
    have bound : 0x800000 ≤ LowerLeaf.bufferBase l := by cases l <;> decide
    exact (out.fixed a d _ (.inr (by omega)) (.inr (.inr (bound.trans lo)))).trans
      ((a.available d).marks q lo hi)

theorem Returned.children (out : Returned h l r u m w f) (a : PairEntry h l u y x m)
    (d : TwoTips h l r u s t z v y) :
    Payload l f (headSlot l) (firstAnswer l h u) ∧
    Payload l f (rightSlot l) (secondAnswer l h u) := by
  obtain ⟨lo,hi,_⟩ := parent_span l
  have par : (parentPtr l).toNat < 0xc0000 := by cases l <;> decide
  have gp : (grand l + 24).toNat < 0xc0000 := by cases l <;> decide
  have keep (q : Word) (hq : (headSlot l).toNat ≤ q.toNat) : f.getMem q = m.getMem q := by
    refine out.mem a d _ (.inr (by omega)) ?_ ?_ (.inr (hi.trans hq))
    all_goals rintro rfl; omega
  have child (q : Word) (hq : (headSlot l).toNat ≤ q.toNat) (limit : q.toNat ≤ 0xfcf000)
      (ans : BitVec 256) (value : Payload l m q ans) : Payload l f q ans := by
    have same (off : Word) (ho : off.toNat < 32) : f.getMem (q + off) = m.getMem (q + off) := by
      apply keep
      rw [BitVec.toNat_add_of_lt (by omega)]
      omega
    unfold Payload
    rw [keep q hq,same _ (by decide),same _ (by decide),same _ (by decide)]
    exact value
  obtain ⟨left,right⟩ := a.records d
  have gap : (headSlot l).toNat + 32 ≤ (rightSlot l).toNat := (first_slots l).1
  have stop := (right_span l).2.1
  exact ⟨child _ (Nat.le_refl _) (head_span l).2.1 _ left,child _ (by omega) (by omega) _ right⟩

#print axioms Returned.receipt
#print axioms Returned.transfer
#print axioms Returned.heap
#print axioms Returned.available
#print axioms Returned.children
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
