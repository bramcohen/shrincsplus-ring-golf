import HT3LaunchVisits2752
import LowerLeafBridge
import SignOwnerPairVisit

/-! A loaded signer bound with the HT3 prefix, lower leaf calls,
offer counts, first tips and ring charged from the image proofs. -/
namespace Alias29.U2752.Signer.Scan.VisitData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
open Attached (Layer)
open Attached.Route (Request Ring Retry)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price menuPrice

variable {entry tree old : MachineState} {h : Hash} {mark : Mark}
  {p : Place} {n b : Nat} {model : PaidLoop St (BitVec 256)}

def lowerWork (seek : Layer → Nat) : Work := ⟨LowerLeaf.All.blocks,seek⟩

def lowerPrice (seek : Layer → Nat) :=
  5375270 + seek .ht2 + seek .ht1 + seek .ht0

theorem lower_total (seek : Layer → Nat) :
    (lowerWork seek).total + 3316765 = lowerPrice seek := by
  have h0 : LowerLeaf.All.blocks .ht0 = 570411 :=
    congrArg Prod.fst (LowerLeaf.All.prices .ht0)
  have h1 : LowerLeaf.All.blocks .ht1 = 917683 :=
    congrArg Prod.fst (LowerLeaf.All.prices .ht1)
  have h2 : LowerLeaf.All.blocks .ht2 = 570411 :=
    congrArg Prod.fst (LowerLeaf.All.prices .ht2)
  simp only [Work.total,lowerWork,lowerPrice,h0,h1,h2]
  omega

/-- Each reached lower request supplies its own search invariant.
Its initial case gets the actual lower leaf run, first tip and reply. -/
def Searches (h : Hash) (entry tree old : MachineState) (mark : Mark) (p : Place)
    (n b : Nat) (seek : Layer → Nat) :=
  ∀ {d l s}, Request region old d p n b l s → Data entry tree s mark →
    ∃ I, Attached.Route.LowerCall.Search h p l
      (Attached.Route.LowerCall.Tip.Rest h l s (Attached.Route.LowerCall.Loaded l h s) (seek l) I)

theorem Searches.runs {seek : Layer → Nat}
    (r : Searches h entry tree old mark p n b seek) :
    Runs h entry tree old mark p n b (lowerWork seek) := by
  intro d l s req data
  obtain ⟨I,search⟩ := r req data
  exact ⟨Attached.Route.LowerCall.Loaded l h s,I,Attached.Route.LowerCall.leaves h l req.base,search⟩

/-- Choose which measured owner prefix supplies the continuation.
Both endpoints retain the full callback allowance. -/
inductive OwnerCut where
  | first
  | pair

def OwnerCut.fits (cut : OwnerCut) (p : Place) (j limit : Nat) : Prop :=
  match cut with
  | .first => j + menuPrice p ≤ limit
  | .pair => j + OwnerLoop.seekPrice p + 99 ≤ limit

def OwnerCut.finish (cut : OwnerCut) (q : Hash) (z tree old s : MachineState) (mark : Mark)
    (p : Place) (n b : Nat) (st : St) (a : BitVec 256) (post : MachineState → Prop)
    (limit : Nat) : Prop :=
  match cut with
  | .first => OwnerLoop.Funded q z tree old s mark p n b st a post limit
  | .pair => OwnerLoop.PairFinish q z tree old s mark p n b st a post limit

variable {cut : OwnerCut}

/-- Only selected visits have a search allowance. A lower selection
pays the ring on reaching it, then the owner works on actual residual
credit with its 722,181 offers. -/
def SearchTasks (cut : OwnerCut) (z : MachineState) (q : Hash) (mark : Mark)
    (model : PaidLoop St (BitVec 256)) :=
  ∀ n b st old, Live z q mark (inv z q mark) (n+1) (b+1) st old →
    let i := 2^25 - (n+1)
    let a := q (SaltWire.index z q i)
    let limit := model.charge n b st a - 1
    let post := after z q mark (inv z q mark) n b (model.visit n b st a)
    ∀ p, Digest.select mark st.1 a = some p →
    ∃ seek : Layer → Nat, 1 + lowerPrice seek ≤ model.charge n b st a ∧
      ∀ s tree, Paying old s i a p → Data z tree old mark →
        Searches q z tree old mark p n b seek ∧
        (∀ t j, j ≤ lowerPrice seek → Path q s t j →
          (∀ l, Retry z q mark (memory z mark) n b st p l t → post t) ∧
          (∀ d, AttachedEntry z q old d n b a p → Ring region old d p n b t →
            cut.fits p j limit)) ∧
        cut.finish q z tree old s mark p n b st a post limit

theorem SearchTasks.remaining (work : SearchTasks cut entry h mark model) :
    Remaining entry h mark model := by
  cases cut
  case' first => apply OwnerLoop.remaining
  case' pair => apply OwnerLoop.remaining_of_pair
  all_goals
    intro n b st old live i a limit post p selected
    obtain ⟨seek,price,r⟩ := work n b st old live p selected
    refine ⟨lowerWork seek,by rw [lower_total]; exact price,?_⟩
    intro s tree pay data
    obtain ⟨runs,exits,finish⟩ := r s tree pay data
    refine ⟨runs.runs,?_,finish⟩
    rw [lower_total]
    exact exits

/-- The remaining HT3 path starts with the first record already saved,
link 0x1010 and frame 256 current. The extra setup block is the seed. -/
theorem cost_from_seek {Out : Type} {T : Tariff}
    {visit : SaltWire.Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
    {blocks : Nat}
    (sk : SecretKey) (m : Message) (h : Hash) (fee : T.skip = 1)
    (rest : let z := initialState legacy2752 .sign (sk,m)
            ∀ s u i j, Entry.Invocation sk m z s →
              LeafMark.Runs .sign h s u i j 380724 → i ≤ 31226465 → j ≤ 89047877 →
              HT3.Launch.First sk h u → Retained.Range h s u 0 389340 i →
              Piece image h (fun t => t.pc = 0x1010 ∧ (t.getReg .x10 ≠ 0 → Chosen z mark t))
                u blocks)
    (fits : 380725 + blocks ≤ T.setup)
    (work : let z := initialState legacy2752 .sign (sk,m)
            SearchTasks cut z h mark (bridge2 T mark visit m z (SaltWire.hide z h))) :
    let z := initialState legacy2752 .sign (sk,m)
    (evalWithAnswerFn h (legacy2752.run .sign (sk,m))).compressions ≤
      PaidSign.count z h (2^25) 26 (bridge2 T mark visit m z (SaltWire.hide z h)) := by
  apply cost (blocks:=380724 + blocks) sk m h fee _ (by omega)
    (paid (input := (sk,m)) work.remaining)
  intro z u call
  exact HT3.Launch.tree_retained call (rest u)

#print axioms lower_total
#print axioms Searches.runs
#print axioms SearchTasks.remaining
#print axioms cost_from_seek
end Alias29.U2752.Signer.Scan.VisitData
