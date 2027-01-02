import SignOwnerPrefixSiblings
import SignOwnerPrefixReturn
import SignRunFrame

/-! Carry the visit data and remaining offer budget from right full
to the final left batch, then execute the root scan and callbacks. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (w small)
open RingRows (Run OutsideMemory)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {s t : MachineState} {h : Tree} {i b c : Nat} {q : Hash}
  {l g : HT3.Loop.Layout} {ys : TopBatch.Items}

/-- Protected words before the first root offer, including the
32-bit credit counter, link, decoded row, selectors and path data. -/
def Saved (s t : MachineState) : Prop :=
  ∀ x : Word, x.toNat < 0x2000 ∨ (0x2060 ≤ x.toNat ∧ x.toNat < 0x101000) ∨
    0xff6000 ≤ x.toNat → t.getMem x = s.getMem x

private theorem halves (x y : Word)
    (lo : (extractWord32 x 0).toNat = (extractWord32 y 0).toNat)
    (hi : (extractWord32 x 1).toNat = (extractWord32 y 1).toNat) : x = y := by
  apply BitVec.eq_of_toNat_eq
  simp [extractWord32,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at lo hi
  have := x.isLt
  have := y.isLt
  omega

theorem Both.saved (a : Both h l g i s) (path : Run q s t b)
    (out : OwnerLoop.Batch q h.seek 90 g 0x101040 128 s t ys b c) : Saved s t := by
  intro x range
  by_cases bad : OutsideMemory x
  · exact path.outside bad
  unfold OutsideMemory at bad
  have node := a.node
  have low := a.low
  have high := a.rightOut
  have cap := a.rightCapacity
  have lower := out.unchanged x.toNat ⟨by omega,by omega⟩ (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have upper := out.unchanged (x.toNat+4) ⟨by omega,by omega⟩ (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have al : x.toNat%8 = 0 := by omega
  have sz := small (n := x.toNat) (by omega)
  have sx := small (n := x.toNat+4) (by omega)
  have first : alignToDword (w x.toNat) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,sz,al,Nat.sub_zero]
  have second : alignToDword (w (x.toNat+4)) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,sx]; omega
  simp only [TopBatch.read,MachineState.getWord32,byteOffset_eq,first,second,sz,sx,al,
    show (x.toNat+4)%8 = 4 by omega] at lower upper
  exact halves _ _ lower upper

/-- The second state is the actual full-handler entry consumed by
the final batch proof. No assumptions on that state's memory are needed. -/
theorem Both.to_last (a : Both h l g i s) (ctrl : Control h s) (hash : Hash) :
    ∃ t b d r, Run hash s t b ∧ b ≤ 2*9667-l.r ∧ d.cap = 9667 ∧
      Last h d 0x101040 128 r t ∧ Control h t ∧ count t = count s ∧ Saved s t := by
  obtain ⟨u,_,_,_,pre,out,seek⟩ := right_child a.toRightChild hash
  have memory := a.saved pre out
  have active := a.active out
  obtain ⟨t,_,_,path,_,done⟩ := finish seek.pc active hash
  have tail := path.replay (R := Run hash) Run.steps Run.hash Run.trans
  have hold : Saved s t := fun x hx =>
    (done.frame.retained active.low active.high x hx).trans (memory x hx)
  obtain ⟨d,last,_,_,cap,_⟩ := done.endAt
  have := out.count
  have := done.capacity
  have := a.rightCapacity
  have := a.capacity
  refine ⟨t,_,d,_,pre.trans tail,by omega,cap.trans a.capacity,last,⟨?_,?_,?_,?_⟩,?_,hold⟩
  · exact (done.frame.regs _ (by decide)).trans ((out.regs _ (by decide)).trans ctrl.ctrl)
  · exact (hold _ (by decide)).trans ctrl.link
  · exact (done.frame.regs _ (by decide)).trans ((out.regs _ (by decide)).trans ctrl.state)
  · intro i il j jl
    change (t.getMem (w (0x28200+i*8192+j*8))).toNat = _
    rw [hold _ (by rw [small (by omega)]; omega)]
    exact ctrl.table i il j jl
  · change extractWord32 (t.getMem 0x100010) 0 = _
    rw [hold 0x100010 (by decide)]; rfl

/-- Both child batches and all callbacks use the same HASH function.
Only the callbacks debit the caller's remaining offer counter. -/
theorem Both.returned (a : Both h l g i s) (ctrl : Control h s) (hash : Hash) :
    ∃ u t insertions offers, Run hash s u insertions ∧ Run hash u t offers ∧
      Run hash s t (insertions+offers) ∧ insertions ≤ 3*9667-l.r ∧
      (count t).toNat + offers = (count s).toNat ∧
      (Callback.Back h t 0 ∨ Callback.Back h t 4 ∨ Callback.Back h t 1) := by
  obtain ⟨v,_,_,_,pre,bound,cap,last,ctl,old,_⟩ := a.to_last ctrl hash
  obtain ⟨u,t,_,_,middle,tail,_,limit,debit,back⟩ := from_child last ctl hash
  have lead := pre.trans middle
  have := a.fits
  have := a.capacity
  exact ⟨u,t,_,_,lead,tail,lead.trans tail,by omega,
    debit.trans (congrArg BitVec.toNat old),back⟩

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
