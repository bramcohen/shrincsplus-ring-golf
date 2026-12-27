import SignHeadPack
import SignWinningPrefix2752

/-! Recover the callback input bounds from the start of the owner
prefix, on the same branch and with the same winning offer. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open RingRows (Run)
open Attached.Route (SameSalt SaltRecords OwnerInputs ThirdFinished)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {s u t root start old d entry : MachineState} {p : Place} {a : BitVec 256}
  {h : Tree} {q : Hash} {x y n b work : Nat} {m : Message} {mark : Mark}
  {l g : HT3.Loop.Layout} {history : Loop.History Place}

def Checked (f : SaltRecords p a old d start) (run : Passage h q l start root t x y)
    (m : Message) (mark : Mark) (s : MachineState) (work : Nat) : Prop :=
  ∃ offer k, y = k+1 ∧ Run q s offer (work+(x+k)) ∧
    ∃ win : Winner h q root offer t k, SameSalt d offer ∧
      SameSalt d (withPair root offer) ∧ query offer = query (withPair root offer) ∧
      let records := (run.children.saved.retains.trans win.kept.retains).records f.toRecords
      LastInputs records → Issued records q m mark s (work+(x+y))

theorem Verified.checked {f : SaltRecords p a old d start}
    {run : Passage h q l start root t x y} (out : Verified f run m mark s work)
    (data : FixedInputs f) (hit : AttachedEntry entry q old d n b a p) :
    Checked f run m mark s work := by
  obtain ⟨u,k,debit,pre,win,salt,pair,same,issue⟩ := out
  refine ⟨u,k,debit,pre,win,salt,pair,same,?_⟩
  intro records last
  have keep := OwnerInputs.retained (run.children.saved.retains.trans win.kept.retains)
  exact issue (data.pack keep hit last)

variable {A : Word → Prop} {i : Nat} {z v : MachineState}
  {st : St} {inv : Invariant}

/-- A successful third menu dispatch leads to the same three exits,
with the earlier fixed fields supplied at the third return. -/
theorem Both.checked (children : Both h l g i start) (ctrl : Control h start)
    (caller : h.link = (Attached.Route.height p).link)
    (f : SaltRecords p a old d t) (data : FixedInputs f)
    (done : ThirdFinished A old d p n b q z v t u)
    (middle : Run q u start work) (keep : OwnerInputs u start)
    (live : Live entry q mark inv (n+1) (b+1) st old)
    (hit : AttachedEntry entry q old d n b a p)
    (loaded : Loop.Loaded entry m)
    (answer : q (SaltWire.index entry q (2^25 - (n+1))) = a)
    (pick : Digest.select mark st.1 a = some p) :
    ∃ j ≤ 1, ∃ frame : OwnerInputs t start, ∃ root last x y,
      ∃ run : Passage h q l start root last x y,
        Run q t last (j+work+(x+y)) ∧ SameSalt d last ∧
          (Retry h q start last (x+y) ∨ Rejected h q start last (x+y) ∨
            Checked (frame.records f) run m mark t (j+work)) := by
  obtain ⟨j,cap,frame,root,last,x,y,run,trace,salt,result⟩ :=
    children.verified ctrl caller f data.header done middle keep live hit loaded answer pick
  refine ⟨j,cap,frame,root,last,x,y,run,trace,salt,?_⟩
  rcases result with retry|stop|yes
  · exact .inl retry
  · exact .inr (.inl stop)
  exact .inr (.inr (yes.checked (data.move frame) hit))

#print axioms Verified.checked
#print axioms Both.checked
end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
