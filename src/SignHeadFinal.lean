import SignPaidVerifier2752
import SignHeadVerified
import SignHeadCalls

/-! Use fixed packer inputs from the reached owner seek rather
than asking for their values again at the winning offer. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores.OwnerOffer (Tree)
open Stores.OwnerOffer.Batch.Prefix (Both Passage Checked Rejected)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {A : Word → Prop} {old s entry u : MachineState} {p : Place}
  {n b cap : Nat} {q : Hash} {a : BitVec 256} {mark : Mark} {m : Message}
  {P : Projection} {st : St} {budget : Layer → Nat}

open Stores.OwnerOffer.Batch (FixedInputs)

def AtFixed (entry : MachineState) (q : Hash) (old : MachineState) (p : Place)
    (n b : Nat) (a : BitVec 256) (u : MachineState) :=
  ∃ d, AttachedEntry entry q old d n b a p ∧
    ∃ f : SaltRecords p a old d u, FixedInputs f

def FixedReturn (entry : MachineState) (n b : Nat) (q : Hash) (p : Place) (a : BitVec 256) (old : MachineState)
    (m : Message) (mark : Mark) (u t : MachineState) (cap : Nat) : Prop :=
  ∃ h : Tree, ∃ l start root work x y d, ∃ f : SaltRecords p a old d start,
    ∃ run : Passage h q l start root t x y,
      AttachedEntry entry q old d n b a p ∧ RingRows.Run q u start work ∧
      OwnerInputs u start ∧ FixedInputs f ∧
      work+(x+y) ≤ cap ∧ RingRows.Run q u t (work+(x+y)) ∧ SameSalt d t ∧
        (Stores.OwnerOffer.Batch.Prefix.Retry h q start t (x+y) ∨
          Rejected h q start t (x+y) ∨ Checked f run m mark u work)

theorem AtFixed.to_return (atThird : AtFixed entry q old p n b a u)
    (full : ToFull q p u cap)
    (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (loaded : Loop.Loaded entry m)
    (answer : q (SaltWire.index entry q (2^25 - (n+1))) = a)
    (select : Digest.select mark st.1 a = some p) :
    Piece image q (fun t => FixedReturn entry n b q p a old m mark u t cap) u cap := by
  obtain ⟨d,hit,f,data⟩ := atThird
  obtain ⟨h,caller,l,g,i,start,work,middle,keep,children,ctrl,room⟩ := full
  obtain ⟨root,last,x,y,run,trace,salt,result⟩ := children.to_salt ctrl caller f data.header middle keep
  have limit := (Nat.add_le_add_left run.bound work).trans room
  have out : FixedReturn entry n b q p a old m mark u last cap := by
    refine ⟨h,l,start,root,work,x,y,d,keep.records f,run,hit,middle,keep,
      data.move keep,limit,trace,salt,?_⟩
    rcases result with retry|stop|yes
    · exact .inl retry
    · exact .inr (.inl stop)
    exact .inr (.inr ((yes.verified caller (keep.header data.header) middle hit loaded
      (Nat.lt_of_succ_le live.fuel.2) answer select).checked (data.move keep) hit))
  obtain ⟨o,path⟩ := trace.piece (post := fun t => FixedReturn entry n b q p a old m mark u t cap) out
  exact ⟨o,path.weaken limit le_rfl⟩

/-- The three lower calls and the ring end at the first seek. These
are the remaining field conditions on its actual records. -/
def Needed (entry : MachineState) (q : Hash) (A : Word → Prop) (old : MachineState)
    (p : Place) (n b : Nat) (a : BitVec 256) : Prop :=
  ∀ {d w v}, AttachedEntry entry q old d n b a p → Search A old d p n b w v →
    ∀ f : SaltRecords p a old d v, HeadTrail f.prior →
      HeadTrail.Inputs f.prior ∧ HeadTrail.Earlier (PathWire.profile p) v

theorem paid_to_checked
    (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (support : ∀ x, A x → RingRows.Storage x)
    (input : ShrincsGolf.Input images2752.sizes .sign)
    (high : Stores.Menu.High (initialState images2752 .sign input) old)
    (loaded : Loop.Loaded entry m)
    (heap : HT3.Children old) (calls : HeadCalls q budget A old p n b) :
    let ans := q (SaltWire.index entry q (2^25 - (n+1)))
    Digest.select mark st.1 ans = some p →
    Paying old s (2^25 - (n+1)) ans p →
    PathWire.ZeroPads old →
    Needed entry q A old p n b ans →
    (∀ u, AtThird entry q A P old p n b ans u → ToFull q p u cap) →
    Piece image q (fun t =>
      (∃ u, AtThird entry q A P old p n b ans u ∧ FixedReturn entry n b q p ans old m mark u t cap) ∨
      (∃ l, Retry entry q mark P n b st p l t)) s
      (allowance budget (RingRows.price (height p).value.toNat 44) + 149 + cap) := by
  intro ans select pay pads need next
  rw [Nat.add_assoc]
  refine (to_seek_head live stable support input high select pay heap calls).bind ?_
  rintro v (⟨d,w,hit,seek,_,f,trail⟩|retry)
  · obtain ⟨data,earlier⟩ := need hit seek f trail
    have fixed : FixedInputs f := ⟨seek.path_header,trail,data,pads,earlier⟩
    refine (seek.third_finished q stable.bounds).bind ?_
    rintro u ⟨t,out⟩
    have moved : P (Bitmap.mem u) :=
      stable.keep _ _ live.tables.2 (fun x hx => out.extra x.val hx)
    have keep := out.owner_inputs
    have third : AtThird entry q A P old p n b ans u :=
      ⟨d,w,v,t,hit,seek,out,moved,⟨keep.records f⟩,keep.header seek.path_header⟩
    have carried : AtFixed entry q old p n b ans u :=
      ⟨d,hit,keep.records f,fixed.move keep⟩
    refine (carried.to_return (next u third) live loaded rfl select).bind (c := 0) ?_
    exact fun _ done => ⟨0,.next (.inl ⟨u,third,done⟩)⟩
  · exact ⟨0,.weaken (.next (.inr retry)) (Nat.zero_le _) le_rfl⟩

#print axioms AtFixed.to_return
#print axioms paid_to_checked
end Alias29.U2752.Signer.Scan.Attached.Route
