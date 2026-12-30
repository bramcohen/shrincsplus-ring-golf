import SignWinningVerify2752
import SignSaltThirdDispatch

/-! Keep both child batches, all earlier offers and the issued
signature on the same owner execution. -/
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

/-- The winning offer state, its exact debit, and the remaining
pre-offer memory conditions for the output theorem. -/
def Verified (f : SaltRecords p a old d start) (run : Passage h q l start root t x y)
    (m : Message) (mark : Mark) (s : MachineState) (work : Nat) : Prop :=
  ∃ offer k, y = k+1 ∧ Run q s offer (work+(x+k)) ∧
    ∃ win : Winner h q root offer t k, SameSalt d offer ∧
      SameSalt d (withPair root offer) ∧ query offer = query (withPair root offer) ∧
      let records := (run.children.saved.retains.trans win.kept.retains).records f.toRecords
      PackInputs records → Issued records q m mark s (work+(x+y))

theorem Winning.verified {f : SaltRecords p a old d start}
    {run : Passage h q l start root t x y} (yes : Winning f run)
    (caller : h.link = (Attached.Route.height p).link)
    (header : PathWire.Header start) (pre : Run q s start work)
    (hit : AttachedEntry entry q old d n b a p)
    (loaded : Loop.Loaded entry m) (hn : n < 2^25)
    (answer : q (SaltWire.index entry q (2^25 - (n+1))) = a)
    (pick : Digest.select mark history a = some p) :
    Verified f run m mark s work := by
  obtain ⟨offer,k,debit,earlier,win,same,pair,queryEq,_⟩ := yes
  have prefixRun := pre.trans earlier
  refine ⟨offer,k,debit,prefixRun,win,same,pair,queryEq,?_⟩
  intro records ok
  have kept := run.children.saved.retains.trans win.kept.retains
  rw [show work+(x+y) = work+(x+k)+1 by omega]
  exact win.issue caller records (kept.header header) prefixRun same hit loaded hn answer pick ok

variable {A : Word → Prop} {i : Nat} {z v : MachineState}
  {st : St} {inv : Invariant}

/-- Start at the third menu return. The intervening run begins only
after that dispatch, and ends at the right full handler. The prefix
then supplies both child batches and all offers up to selection. -/
theorem Both.verified (children : Both h l g i start) (ctrl : Control h start)
    (caller : h.link = (Attached.Route.height p).link)
    (f : SaltRecords p a old d t) (header : PathWire.Header t)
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
            Verified (frame.records f) run m mark t (j+work)) := by
  obtain ⟨j,cap,path,held⟩ := done.run
  have pre := path.trans middle
  have frame := held.trans keep
  obtain ⟨root,last,x,y,run,trace,salt,result⟩ :=
    children.to_salt ctrl caller f header pre frame
  refine ⟨j,cap,frame,root,last,x,y,run,trace,salt,?_⟩
  rcases result with retry|stop|yes
  · exact .inl retry
  · exact .inr (.inl stop)
  exact .inr (.inr (yes.verified caller (frame.header header) pre hit loaded
    (Nat.lt_of_succ_le live.fuel.2) answer pick))

#print axioms Winning.verified
#print axioms Both.verified
end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
