import Uniform2752NonceDeskComparison
import Uniform2752NonceDirectCache

/-! NonceDeskPresence2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

open _root_.Alias29.U2752 (legacy2752)
namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]

    (d : DirectData (Member F T a D R)) (hb : Bank.book ⊆ D) (Q : ℕ)
open Short2755.Primary.RootGame.Alias29.External (Game config)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab opening FibTab)
open ReaderService ReaderService.VisibleDesk

variable {B : Type}

open ReturnChoice.Source (ReceiptRule ReceiptQuery)
variable (policy : ReceiptRule)
    {I : Type} (xs : I → PaidCopy (Member F T a D R) B (Q - 6))


def receiptAt (x : PaidCopy (Member F T a D R) B (Q - 6)) (m : Message) :
    ReceiptQuery Supplier.Var :=
  let r := compiled (directRows d hb) Q x.member
  let h := ordinaryHash x.member
  ⟨issuedSource d hb Q x.member,D,policy,
    opening (config r.signing.game) (starts r.signing.salt) (r.signing.digest r.menu h) m⟩

def CatalogOn : Prop :=
  ∀ i, d.catalog (xs i).member =
    (issuedSource d hb Q (xs i).member).reachedTableBy D policy

theorem catalogOn_reached :
    CatalogOn (withReachedCatalogBy d hb Q policy) hb Q policy xs :=
  fun _ => rfl

theorem payload_receipt (cat : CatalogOn d hb Q policy xs)
    (i : I) (es : History size) (m : Message) :
    (paidCopy d hb Q (xs i)).payload es m =
      (receiptAt d hb Q policy (xs i) m).output := by
  simp only [ordinaryReply,cat i,receiptAt,ReceiptQuery.output,ReceiptQuery.table]

def PairTest : Prop :=
  ∀ i j es fs m,
    (paidCopy d hb Q (xs i)).Signs es m →
    (paidCopy d hb Q (xs j)).Signs fs m →
    (xs i).tag = (xs j).tag →
    (paidCopy d hb Q (xs i)).entries es = (paidCopy d hb Q (xs j)).entries fs →
    (paidCopy d hb Q (xs i)).lookup m = (paidCopy d hb Q (xs j)).lookup m →
    (receiptAt d hb Q policy (xs i) m).Agree (receiptAt d hb Q policy (xs j) m)

def SignTest : Prop :=
  ∀ b E m l, UniqueAt (SignAt (fun i => paidCopy d hb Q (xs i)) b E m l)

theorem signTest_of_pair (cat : CatalogOn d hb Q policy xs)
    (test : PairTest d hb Q policy xs) : SignTest d hb Q xs := by
  intro b E m l
  rintro y z ⟨i,es,si,bi,ei,li,rfl⟩ ⟨j,fs,sj,bj,ej,lj,rfl⟩
  have h := test i j es fs m si sj (bi.trans bj.symm) (ei.trans ej.symm) (li.trans lj.symm)
  rw [payload_receipt d hb Q policy xs cat i, payload_receipt d hb Q policy xs cat j]
  exact ReturnChoice.Source.ReceiptQuery.sameOutput _ _ h

theorem pair_of_signTest (cat : CatalogOn d hb Q policy xs)
    (unique : ∀ i m, UniqueAt (receiptAt d hb Q policy (xs i) m).Candidate)
    (test : SignTest d hb Q xs) : PairTest d hb Q policy xs := by
  intro i j es fs m si sj b e l
  apply (ReturnChoice.Source.ReceiptQuery.agree_iff _ _ (unique i m) (unique j m)).mpr
  rw [← payload_receipt d hb Q policy xs cat i es m,
      ← payload_receipt d hb Q policy xs cat j fs m]
  exact test (xs j).tag ((paidCopy d hb Q (xs j)).entries fs) m
    ((paidCopy d hb Q (xs j)).lookup m) _ _
    ⟨i,es,si,b,e,l,rfl⟩ ⟨j,fs,sj,rfl,rfl,rfl,rfl⟩

#print axioms catalogOn_reached
#print axioms payload_receipt
#print axioms signTest_of_pair
#print axioms pair_of_signTest
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
