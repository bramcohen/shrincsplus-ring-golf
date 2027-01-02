import Uniform2752NonceOwnerStart
import Uniform2752NonceOwnerOrdered
import Uniform2752NoncePaidCatalog

/-! Census 9.3: ReachedPaidCells with no carry hypothesis, following
docs/reduction/Carbon3ReachedPaidCells.md §6.2 and §8 (bramcohen/carbon-3-reached-paid-cells). The carry
word at a place is read off any eligible paid run there (§8.2, offerCarry); eligibility depends
only on the member's raw table and ordinary hash, and two eligible runs at one place have equal
carries. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2754.Compiler
open CappedWriter (Trial size)
open Uniform2752.Reader.PM
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.Signer.Scan.Attached (threeWords)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (PaidKept OrdinaryRows)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (input result)
open _root_.Alias29.U2752.LogHeap.Logical (Inputs Heap)
open _root_.Alias29.U2752.LogHeap.Logical.Traverse (Won)
open _root_.Alias29.U2754.Images
open ReaderService (TicketRow)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book


namespace ReturnChoice.Source
variable {V : Type} {D : Finset Query} {s : Source V} {l : Receipt}
  {w : Trial Empty} {m : Message} {z : Signature size} {q : TicketRow.Key}
open Uniform2752.Reader.PlaceLayers (layerLeaves)
open _root_.Alias29.U2752.Top.Mem.SignerHeap (topFields inputLeaves)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Launch ReturnedOffer)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (RingCut Search)

variable {x y : Paid} {d e u v : MachineState}

/-- The three layer searches of a ring cut, each with its hit. -/
theorem ringSearches (c : RingCut x d e v) :
    ∀ k, ∃ a b t, Search x d e k (input x k) a b t ∧ t.getReg .x10 = 1 := by
  obtain ⟨_,_,_,_,c0,h0⟩ := c
  intro k
  cases c0 with
  | low c1 h1 =>
    cases c1 with
    | mid _ h2 =>
      cases k with
      | ht2 => exact ⟨_,_,_,h2.search,h2.one⟩
      | ht1 => exact ⟨_,_,_,h1.search,h1.one⟩
      | ht0 => exact ⟨_,_,_,h0.search,h0.one⟩

/-- A paid run fixed by (raw table, hash) alone, with a launch and a ring cut: no menu, trial,
message, key or receipt. Every ReturnedOffer carries the launch and the ring cut. -/
def EligiblePaid (raw : RawTable) (h : Hash) (x : Paid) : Prop :=
  (∃ d e u, Launch x d e ∧ RingCut x d e u) ∧
  evalWithAnswerFn x.h (Top.leaves x.sk) =
    evalWithAnswerFn (TopReplay.mixed raw h) (layerLeaves 0 3 0) ∧
  TopReplay.CoeffAt x.sk raw x.h ∧ TopReplay.Scheduled raw h x.h ∧
  ∀ q, DirectGate.Direct q → x.h q = h q

theorem ReturnedOffer.cut {t : MachineState} (o : ReturnedOffer x v t) :
    ∃ d e u, Launch x d e ∧ RingCut x d e u := by
  obtain ⟨d,e,u,_,_,_,lx,cut,_⟩ := o
  exact ⟨d,e,u,lx,cut⟩

theorem Receipt.At.eligiblePaid (al : l.At s w m q z) (reach : s.Reached D w m z)
    (hb : Bank.book ⊆ D) (fixed : DirectGate.Fixed s.menu)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb) :
    EligiblePaid s.raw s.hash l.x := by
  obtain ⟨cx,sx⟩ := al.setupBuilder reach hb pack
  refine ⟨ReturnedOffer.cut l.offer,?_,cx,sx,al.directReads reach.fit hb fixed⟩
  obtain ⟨_,_,lc,_,_,_,_,_,la,_,lk⟩ := reach.fit
  rw [al.hash,al.sk]
  exact TopReplay.trueLeaf la lk hb lc pack

/-- Two eligible paid runs at one place have equal ht0 carries: the upperAndCarry cascade, with
the common top leaves from the (raw, hash) equation instead of a shared ticket. -/
theorem EligiblePaid.carry {raw : RawTable} {h : Hash}
    (ex : EligiblePaid raw h x) (ey : EligiblePaid raw h y) (place : x.p = y.p) :
    (result x .ht0).2.2 = (result y .ht0).2.2 := by
  obtain ⟨⟨d,e,_,lx,cx'⟩,lvx,cx,sx,dx⟩ := ex
  obtain ⟨⟨d',e',_,ly,cy'⟩,lvy,cy,sy,dy⟩ := ey
  have pass : evalWithAnswerFn x.h (Top.fullPass (inputLeaves x.h x.sk)) =
      evalWithAnswerFn y.h (Top.fullPass (inputLeaves y.h y.sk)) := by
    unfold inputLeaves
    rw [lvx.trans lvy.symm]
    exact TopReplay.passRead _ _ _ (fun t ht => (dx t ht).trans (dy t ht).symm)
  obtain ⟨top,_⟩ := topFields lx ly place pass
  have target : e.getMem 0x18f0 = e'.getMem 0x18f0 := by
    rw [lx.top.target,ly.top.target,top.2]
  have step (k : Attached.Layer) (inc : input x k = input y k) :
      (result x k).2 = (result y k).2 := by
    obtain ⟨_,_,_,search,one⟩ := ringSearches cx' k
    obtain ⟨_,_,_,other,two⟩ := ringSearches cy' k
    exact (search.commonWon other one two lx ly place cx cy sx sy
      (fun t ht => (dy t ht.1).trans (dx t ht.1).symm) target inc).2
  have high := step .ht2 rfl
  have mid := step .ht1 (congrArg Prod.snd high)
  exact congrArg Prod.snd (step .ht0 (congrArg Prod.snd mid))

theorem EligiblePaid.carry_lt {raw : RawTable} {h : Hash} (ex : EligiblePaid raw h x) :
    (result x .ht0).2.2 < 2^64 := by
  obtain ⟨⟨_,_,_,_,cut⟩,_⟩ := ex
  obtain ⟨_,_,_,search,one⟩ := ringSearches cut .ht0
  obtain ⟨_,_,a⟩ := search.aligned
  rcases a with ⟨zero,_⟩ | ⟨_,_,_,_,_,bx,cx,_⟩
  · exact absurd (zero.symm.trans one) (by decide)
  · rw [_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.selectedResult bx cx]
    exact BitVec.isLt _

#print axioms ringSearches
#print axioms Receipt.At.eligiblePaid
#print axioms EligiblePaid.carry
#print axioms EligiblePaid.carry_lt
end ReturnChoice.Source

open Short2755.Primary.RootGame.FitsCert (P)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
variable [MemberTab (Member F T a D R) D]


open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Physical (Slot)
open Count (Snapshot)

open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (PaidKept LocalSeek localStart)
open ReturnChoice.Source (Receipt paidReceipt)


open ShrincsGolf.Riscv RiscvZkvm.Rv64
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (PaidKept)
open ReturnChoice.Source (Receipt)

/-- One carry word per member and place, read off any eligible paid run at that place. It
depends only on the member's raw table and ordinary hash, so no OwnerInputs (and no menu) enter
it. Census 9.3, docs/reduction/Carbon3ReachedPaidCells.md §8.2 (offerCarry). -/
def offerCarry (t : Member F T a D R) (p : P) : Fin (2^64) :=
  if e : ∃ x : Paid, x.p = p ∧ ReturnChoice.Source.EligiblePaid t.val.2.1.1 (ordinaryHash t) x then
    ⟨(_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.result e.choose .ht0).2.2, e.choose_spec.2.carry_lt⟩
  else 0

theorem offerCarry_eq {t : Member F T a D R} {x : Paid}
    (ex : ReturnChoice.Source.EligiblePaid t.val.2.1.1 (ordinaryHash t) x) :
    (offerCarry t x.p).val = (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.result x .ht0).2.2 := by
  have e : ∃ y : Paid, y.p = x.p ∧ ReturnChoice.Source.EligiblePaid t.val.2.1.1 (ordinaryHash t) y :=
    ⟨x,rfl,ex⟩
  unfold offerCarry
  rw [dif_pos e]
  exact e.choose_spec.2.carry ex e.choose_spec.1

variable (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ) (t : Member F T a D R)

theorem reachedCarry_offer : ReachedCarry input d f offerCarry hb Q t := by
  dsimp only [ReachedCarry]
  intro w m z reach q _ l al _ _ _
  exact offerCarry_eq (al.eligiblePaid reach hb
    (directFixed (orderedData d (f.withCarry input offerCarry)) hb Q t) rfl)

theorem reachedStart_offer : ReachedStart d (f.withCarry input offerCarry) hb Q t :=
  (reachedStart_iff input d f offerCarry hb Q t).mpr (reachedCarry_offer input d f hb Q t)

theorem paidCells_offer :
    (issuedSource (orderedData d (f.withCarry input offerCarry)) hb Q t).ReachedPaidCells D :=
  (orderedObservation d _ hb Q t (reachedStart_offer input d f hb Q t)).cells hb
    (directFixed (orderedData d (f.withCarry input offerCarry)) hb Q t) rfl

#print axioms offerCarry_eq
#print axioms reachedCarry_offer
#print axioms reachedStart_offer
#print axioms paidCells_offer
end SignedRow

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
