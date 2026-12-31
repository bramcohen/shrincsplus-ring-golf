import SignWinningPrefix2752

/-! From a paid visit to the retry, failure or chosen signing
continuation with the original digest and a fixed hash function. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores.OwnerOffer (Tree)
open Stores.OwnerOffer.Batch.Prefix (Both Passage Verified Rejected)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {A : Word → Prop} {old s entry u : MachineState} {p : Place}
  {n b cap : Nat} {q : Hash} {a : BitVec 256} {mark : Mark} {m : Message}
  {P : Projection} {st : St} {budget : Layer → Nat}

/-- The open owner interval ends at the right full handler. Reserve
the proved child allowance plus the actual remaining offer counter. -/
def ToFull (q : Hash) (p : Place) (u : MachineState) (cap : Nat) : Prop :=
  ∃ h : Tree, h.link = (height p).link ∧
    ∃ l g i start work, RingRows.Run q u start work ∧ OwnerInputs u start ∧
      Both h l g i start ∧ Stores.OwnerOffer.Batch.Control h start ∧
      work + (3*9667-l.r+(Stores.OwnerOffer.count start).toNat) ≤ cap

def AtThird (entry : MachineState) (q : Hash) (A : Word → Prop) (P : Projection)
    (old : MachineState) (p : Place) (n b : Nat) (a : BitVec 256) (u : MachineState) :=
  ∃ d w v t, AttachedEntry entry q old d n b a p ∧ Search A old d p n b w v ∧
    ThirdFinished A old d p n b q w v t u ∧ P (Bitmap.mem u) ∧
    Nonempty (SaltRecords p a old d u) ∧ PathWire.Header u

/-- The last state is the actual return from the scan. The successful
alternative names the offer, the signed bytes and their verifier test
under the pre-offer link and field bounds. -/
def FromThird (entry : MachineState) (n b : Nat) (q : Hash) (p : Place) (a : BitVec 256) (old : MachineState)
    (m : Message) (mark : Mark) (u t : MachineState) (cap : Nat) : Prop :=
  ∃ h : Tree, ∃ l start root work x y d, ∃ f : SaltRecords p a old d start,
    ∃ run : Passage h q l start root t x y,
      AttachedEntry entry q old d n b a p ∧ RingRows.Run q u start work ∧
      OwnerInputs u start ∧ PathWire.Header start ∧
      work+(x+y) ≤ cap ∧ RingRows.Run q u t (work+(x+y)) ∧ SameSalt d t ∧
        (Stores.OwnerOffer.Batch.Prefix.Retry h q start t (x+y) ∨
          Rejected h q start t (x+y) ∨ Verified f run m mark u work)

theorem AtThird.to_return (atThird : AtThird entry q A P old p n b a u)
    (full : ToFull q p u cap)
    (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (loaded : Loop.Loaded entry m)
    (answer : q (SaltWire.index entry q (2^25 - (n+1))) = a)
    (select : Digest.select mark st.1 a = some p) :
    Piece image q (fun t => FromThird entry n b q p a old m mark u t cap) u cap := by
  obtain ⟨d,_,_,_,hit,_,_,_,⟨f⟩,header⟩ := atThird
  obtain ⟨h,caller,l,g,i,start,work,middle,keep,children,ctrl,room⟩ := full
  obtain ⟨root,last,x,y,run,trace,salt,result⟩ := children.to_salt ctrl caller f header middle keep
  have limit := (Nat.add_le_add_left run.bound work).trans room
  have out : FromThird entry n b q p a old m mark u last cap := by
    refine ⟨h,l,start,root,work,x,y,d,keep.records f,run,hit,middle,keep,
      keep.header header,limit,trace,salt,?_⟩
    rcases result with retry|stop|yes
    · exact .inl retry
    · exact .inr (.inl stop)
    exact .inr (.inr (yes.verified caller (keep.header header) middle hit loaded
      (Nat.lt_of_succ_le live.fuel.2) answer select))
  obtain ⟨o,path⟩ := trace.piece (post := fun t => FromThird entry n b q p a old m mark u t cap) out
  exact ⟨o,path.weaken limit le_rfl⟩

/-- Use the current salt slot itself. No independent index bound,
assumption about saved limbs, or verifier parse is needed. -/
theorem paid_to_return
    (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (support : ∀ x, A x → RingRows.Storage x)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) old)
    (loaded : Loop.Loaded entry m)
    (heap : HT3.Children old) (calls : SaltCalls q budget A old p n b) :
    let ans := q (SaltWire.index entry q (2^25 - (n+1)))
    Digest.select mark st.1 ans = some p →
    Paying old s (2^25 - (n+1)) ans p →
    (∀ u, AtThird entry q A P old p n b ans u → ToFull q p u cap) →
    Piece image q (fun t =>
      (∃ u, AtThird entry q A P old p n b ans u ∧ FromThird entry n b q p ans old m mark u t cap) ∨
      (∃ l, Retry entry q mark P n b st p l t)) s
      (allowance budget (RingRows.price (height p).value.toNat 44) + 149 + cap) := by
  intro ans select pay next
  refine (to_third_finished_salt live stable support input high select pay heap calls).bind ?_
  rintro u (reached|retry)
  · have a : AtThird entry q A P old p n b ans u := reached
    have rest := a.to_return (next u a) live loaded rfl select
    refine rest.bind (c := 0) ?_
    intro t out
    exact ⟨0,.next (.inl ⟨u,a,out⟩)⟩
  · exact ⟨0,.weaken (.next (.inr retry)) (Nat.zero_le _) le_rfl⟩

#print axioms AtThird.to_return
#print axioms paid_to_return
end Alias29.U2752.Signer.Scan.Attached.Route
