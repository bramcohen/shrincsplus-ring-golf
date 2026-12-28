import Uniform2752JoinBilled

/-! Price a visit using the caller's hash, place and answer. The recipe
chooses the tree and leaf preparation once for all admissible states.
The least upper bound is taken over natural-number bills, including the
flat recovery price. A nonclean recipe is priced at the flat cap. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer (Tree)
open Uniform2752.JoinReuse (Pair)
open Uniform2752.Digest (Place)
open TopBatch (w read)
open JoinSweep (Plan Travel ModeZero AllSaved Covered RootData Offers AtSeek Issued cost)
open LowerFrames (seekPC base)
open RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

variable {s t u : MachineState} {l : Layer} {plan r : Plan} {out : List Pair}
  {q : Hash} {T : Tree} {f : Tree.Prepare} {n : Nat}
open JoinSweep (cursorAt stepAt prior)

open JoinSweep (CleanHeap LeafInputs producerLimit)
variable {A : Word → Prop} {old decoded : MachineState} {p : Place}
  {b leafPrice : Nat}


open scoped Classical

abbrev Recipe := Hash → Place → BitVec 256 → Layer → Tree × Tree.Prepare

variable {a : BitVec 256} {R : Recipe} {cap : Nat}

def flatFee (l : Layer) := producerLimit l + (LowerFrames.offers l).toNat

structure VisitInput (p : Place) (l : Layer) (v : MachineState) : Prop where
  pc : v.pc = LowerFrames.resumePC l
  env : Environment l v
  coords : ∃ d, Stores.Decoded d p ∧ ∀ x, Fields x → v.getMem x = d.getMem x

def AdmissibleFee (l : Layer) (q : Hash) (p : Place) (T : Tree) (f : Tree.Prepare)
    (fee : Nat) : Prop :=
  (∃ clean : CleanHeap l q T f, ∃ v, VisitInput p l v ∧ LeafInputs l q v T f ∧ Billed clean p v fee) ∨
    (¬ CleanHeap l q T f ∧ fee = flatFee l)

theorem AdmissibleFee.flat (bill : AdmissibleFee l q p T f n) : n ≤ flatFee l := by
  rcases bill with ⟨_,_,_,_,charge⟩ | ⟨_,eq⟩
  · exact charge.flat
  · exact eq.le

theorem fee_bound_exists (l : Layer) (q : Hash) (p : Place) (T : Tree) (f : Tree.Prepare) :
    ∃ b, ∀ fee, AdmissibleFee l q p T f fee → fee ≤ b :=
  ⟨flatFee l,fun _ bill => bill.flat⟩

def visitFee (R : Recipe) (l : Layer) (q : Hash) (p : Place) (a : BitVec 256) :=
  Nat.find (fee_bound_exists l q p (R q p a l).1 (R q p a l).2)

def visitPrice (R : Recipe) (leafPrice : Nat) (l : Layer) (q : Hash) (p : Place)
    (a : BitVec 256) := leafPrice + visitFee R l q p a

theorem visitFee_le_iff :
    visitFee R l q p a ≤ cap ↔
      ∀ fee, AdmissibleFee l q p (R q p a l).1 (R q p a l).2 fee → fee ≤ cap := by
  unfold visitFee
  constructor
  · intro le fee bill
    exact (Nat.find_spec (fee_bound_exists l q p (R q p a l).1 (R q p a l).2) fee bill).trans le
  · exact Nat.find_min' (fee_bound_exists l q p (R q p a l).1 (R q p a l).2)

theorem visitPrice_flat (R : Recipe) (leafPrice : Nat) (l : Layer) (q : Hash) (p : Place)
    (a : BitVec 256) :
    visitPrice R leafPrice l q p a ≤ leafPrice + producerLimit l + (LowerFrames.offers l).toNat := by
  rw [visitPrice,Nat.add_assoc]
  exact Nat.add_le_add_left (visitFee_le_iff.mpr fun _ bill => bill.flat) _

theorem visitPrice_dirty (bad : ¬ CleanHeap l q (R q p a l).1 (R q p a l).2) :
    visitPrice R leafPrice l q p a = leafPrice + flatFee l := by
  have low : flatFee l ≤ visitFee R l q p a :=
    visitFee_le_iff.mp (le_refl (visitFee R l q p a)) _ (.inr ⟨bad,rfl⟩)
  have hi : visitFee R l q p a ≤ flatFee l := visitFee_le_iff.mpr fun _ bill => bill.flat
  rw [visitPrice,le_antisymm hi low]

theorem clean_visit_piece (req : Request A old decoded p n b l s)
    (ok : ∀ x, A x → Safe x) (covers : ∀ x, CountCell x → A x)
    (tab : allCounts (Bitmap.mem old))
    (leaves : Leaves q l s (fun v => LeafInputs l q v (R q p a l).1 (R q p a l).2) leafPrice)
    (clean : CleanHeap l q (R q p a l).1 (R q p a l).2) :
    PaidSign.Piece image q (fun t => Report A p l s t ∧ Preserved s t) s
      (visitPrice R leafPrice l q p a) := by
  have counts := allCounts.preserve (t := s) tab (fun x hx => req.extra x (covers x hx))
  obtain ⟨entryState,go,enter⟩ := LowerFrames.entry req.pc
  rw [req.link] at enter
  obtain ⟨v,k,path,price,out,data⟩ := leaves entryState enter
  have keep := (prologue enter).trans out.frame
  have env : Environment l v :=
    ⟨out.base.trans ((enter.kept .x2 (by decide)).trans req.base),out.link.trans enter.saved,
      keep.counts counts⟩
  obtain ⟨t,m,fee,rest,limit,done,bill⟩ := charged_run clean data out.pc env p
  have first : Run q s entryState 0 := .steps go
  have combined := done.pre keep
  have input : VisitInput p l v := by
    refine ⟨out.pc,env,decoded,req.coords,?_⟩
    intro x hx
    exact (keep.frame ok x (.inr (.inr (.inr (.inr hx))))).trans (req.fields x hx)
  have le : fee ≤ visitFee R l q p a :=
    visitFee_le_iff.mp (le_refl (visitFee R l q p a)) fee (.inl ⟨clean,v,input,data,bill⟩)
  obtain ⟨o,w⟩ := (first.trans (path.trans rest)).piece
    (post := fun t => Report A p l s t ∧ Preserved s t) ⟨combined.report ok,combined.frame⟩
  exact ⟨o,w.weaken (by unfold visitPrice;omega) le_rfl⟩

#print axioms visitPrice_flat
#print axioms visitPrice_dirty
#print axioms clean_visit_piece
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
