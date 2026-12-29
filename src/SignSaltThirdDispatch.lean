import SignMenuThirdDispatch
import SignSaltVisits

/-! Apply the third dispatch to the paid path. The unproved owner work
for the right full handler now starts after the comparison or insertion. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {A : Word → Prop} {old s entry : MachineState} {p : Place}
  {n b : Nat} {q : Hash} {a : BitVec 256} {mark : Mark}
  {P : Projection} {st : St} {budget : Layer → Nat}

/-- The existing tree calls are unchanged. The owner search now
includes the possible pair after the third visit. -/
theorem to_third_finished_salt
    (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (support : ∀ x, A x → RingRows.Storage x)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (heap : HT3.Children old)
    (calls : SaltCalls q budget A old p n b) :
    Piece image q (fun u =>
      (∃ d w v t, AttachedEntry entry q old d n b a p ∧ Search A old d p n b w v ∧
        ThirdFinished A old d p n b q w v t u ∧ P (Bitmap.mem u) ∧
        Nonempty (SaltRecords p a old d u) ∧ PathWire.Header u) ∨
      (∃ l, Retry entry q mark P n b st p l u)) s
      (allowance budget (RingRows.price (height p).value.toNat 44) + 149) := by
  refine (to_seek_salt live stable support input high select pay heap calls).bind ?_
  rintro v (⟨d,w,hit,seek,_,⟨f⟩⟩|retry)
  · refine PaidSign.Piece.bind (c := 0) (seek.third_finished q stable.bounds) ?_
    rintro u ⟨t,out⟩
    have moved : P (Bitmap.mem u) :=
      stable.keep _ _ live.tables.2 (fun x hx => out.extra x.val hx)
    exact ⟨0,.next (.inl ⟨d,w,v,t,hit,seek,out,moved,⟨out.owner_inputs.records f⟩,
      out.owner_inputs.header seek.path_header⟩)⟩
  · exact ⟨0,.weaken (.next (.inr retry)) (by decide) le_rfl⟩

#print axioms to_third_finished_salt
end Alias29.U2752.Signer.Scan.Attached.Route

namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open RingRows (Run)
open PathWire (Header)
open Attached.Route (SameSalt SaltRecords OwnerInputs ThirdFinished)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {A : Word → Prop} {s v t u start old d : MachineState} {h : Tree} {q : Hash}
  {p : Place} {a : BitVec 256} {i n b work : Nat} {l g : HT3.Loop.Layout}

/-- Starting at the third return, require a run and memory agreement
only from the new endpoint to the right full handler. -/
theorem Both.after_third (children : Both h l g i start) (ctrl : Control h start)
    (caller : h.link = (Attached.Route.height p).link)
    (f : SaltRecords p a old d t) (header : Header t)
    (done : ThirdFinished A old d p n b q s v t u)
    (middle : Run q u start work) (keep : OwnerInputs u start) :
    ∃ j ≤ 1, ∃ frame : OwnerInputs t start, ∃ root z x y, ∃ run : Passage h q l start root z x y,
      Run q t z (j+work+(x+y)) ∧ SameSalt d z ∧
      (Retry h q start z (x+y) ∨ Rejected h q start z (x+y) ∨ Winning (frame.records f) run) := by
  obtain ⟨j,le,path,moved⟩ := done.run
  exact ⟨j,le,moved.trans keep,children.to_salt ctrl caller f header (path.trans middle)
    (moved.trans keep)⟩

#print axioms Both.after_third
end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
