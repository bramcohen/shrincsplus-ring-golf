import ReaderLinkFull2752
import Uniform2752ReaderProgram
import Alias29ColumnContest

/-! ReaderLinkProgram2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open OracleComp
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752.Coupled (Cells)
open _root_.Uniform2752.Reader.Program (queryList queryList_cons)
open _root_.Uniform2752.Reader.PM (Tab)
namespace Exposure
variable {D : Finset Query} {β B : Type}

def localCell (D : Finset Query) (q : Query) : Option (Cells D) :=
  if h : q ∈ D then some ⟨q,h⟩ else none

def slot (p : OracleComp HashSpec β) (f : Tab D) (i : ℕ) :=
  ((queryList (extend D ∅ f) p)[i]?).bind (localCell D)

theorem slot_congr (f g : Tab D) (p : OracleComp HashSpec β) (i : ℕ)
    (same : ∀ j < i, ∀ c, slot p f j = some c → f c = g c) :
    slot p f i = slot p g i := by
  induction p using OracleComp.inductionOn generalizing i with
  | pure b => simp [slot]
  | query_bind q k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hq : extend D ∅ f q = extend D ∅ g q := by
        by_cases h : q ∈ D
        · have e := same 0 (Nat.zero_lt_succ i) ⟨q,h⟩ (by
            change localCell D q = _
            exact dif_pos h)
          simp only [extend,dif_pos h,e]
        · simp only [extend,dif_neg h]
      change slot (k (extend D ∅ f q)) f i = slot (k (extend D ∅ g q)) g i
      rw [← hq]
      exact ih (extend D ∅ f q) i fun j hj c hit =>
        same (j+1) (Nat.succ_lt_succ hj) c hit

def programScan (D : Finset Query) (n : ℕ) (p : OracleComp HashSpec β) : TableScan D n where
  ask f i := slot p f i.val
  stable := by
    intro f g i same
    exact slot_congr f g p i.val fun j hj =>
      same ⟨j,lt_trans hj i.isLt⟩ hj

theorem slot_hit (p : OracleComp HashSpec β) (f : Tab D) (i : ℕ) (c : Cells D) :
    slot p f i = some c ↔ (queryList (extend D ∅ f) p)[i]? = some c.val := by
  unfold slot
  cases h : (queryList (extend D ∅ f) p)[i]? with
  | none => simp
  | some q =>
    change localCell D q = some c ↔ some q = some c.val
    constructor
    · intro eq
      unfold localCell at eq
      split at eq
      · exact congrArg (fun a : Cells D => some a.val) (Option.some.inj eq)
      · contradiction
    · intro eq
      obtain rfl := Option.some.inj eq
      exact dif_pos c.property

theorem program_used (p : OracleComp HashSpec β) (f : Tab D)
    (len : (queryList (extend D ∅ f) p).length ≤ N) (q : Query) :
    q ∈ used (programScan D N p) f ↔ q ∈ D ∧ q ∈ queryList (extend D ∅ f) p := by
  rw [used,mem_filter]
  refine and_congr_right fun hq => ?_
  constructor
  · rintro ⟨i,c,hit,rfl⟩
    exact List.mem_of_getElem? ((slot_hit p f i.val c).mp hit)
  · intro h
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    refine ⟨⟨i,lt_of_lt_of_le hi len⟩,⟨q,hq⟩,(slot_hit p f i _).mpr ?_,rfl⟩
    rw [List.getElem?_eq_getElem hi,e]

#print axioms slot_congr
#print axioms programScan
#print axioms slot_hit
#print axioms program_used
end Exposure
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
