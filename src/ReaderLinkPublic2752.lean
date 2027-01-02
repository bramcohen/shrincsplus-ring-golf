import ReaderLinkProgram2752
import Uniform2754TransportBottomDriverService

/-! ReaderLinkPublic2752. -/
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

open OracleComp Uniform2754.Compiler
open _root_.Alias29.Contest (extend Programs)
open _root_.Alias29.U2752.Coupled (Cells)
open _root_.Uniform2752.Reader.PM (Tab)
namespace Exposure
variable {D : Finset Query} {sz : Sizes}

abbrev Reply (sz : Sizes) := History sz → Message → Option (Signature sz)

def address (D : Finset Query) : Session sz → Option (Cells D)
  | (.ask q _,_) => localCell D q
  | _ => none

variable (r : Reply sz)

def advance (h : Hash) : Session sz → Session sz
  | (.done b,es) => (.done b,es)
  | (.ask q k,es) => (k (h q),.read q (h q) :: es)
  | (.sign m k,es) => (k (r es m),.issue m (r es m) :: es)

variable (t : Raw sz Bool)

def replay (f : Tab D) : ℕ → Session sz
  | 0 => (t,[])
  | i+1 => advance r (extend D ∅ f) (replay f i)

theorem advance_eq (x y : Tab D) (s : Session sz)
    (same : ∀ c, address D s = some c → x c = y c) :
    advance r (extend D ∅ x) s = advance r (extend D ∅ y) s := by
  rcases s with ⟨raw,es⟩
  cases raw with
  | done | sign => rfl
  | ask q k =>
    by_cases h : q ∈ D
    · have eq := same ⟨q,h⟩ (by simp [address,localCell,h])
      simp only [advance,extend,dif_pos h,eq]
    · simp only [advance,extend,dif_neg h]

theorem replay_eq (x y : Tab D) (i : ℕ)
    (same : ∀ j < i, ∀ c, address D (replay r t x j) = some c → x c = y c) :
    replay r t x i = replay r t y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have prev := ih fun j hj => same j (Nat.lt_succ_of_lt hj)
    rw [replay,replay,← prev]
    exact advance_eq r x y _ (same i (Nat.lt_succ_self i))

def sessionScan (D : Finset Query) (n : ℕ) : TableScan D n where
  ask f i := address D (replay r t f i.val)
  stable := by
    intro x y i same
    exact congrArg (address D) (replay_eq r t x y i.val fun j hj =>
      same ⟨j,lt_trans hj i.isLt⟩ hj)

variable {K : Type} (pg : Programs sz) (sk : SecretKey)
    (p : Service sz K) (f : Tab D)

def matchesSign (h : Hash) : Session sz → Prop
  | (.sign m _,es) => r es m = evalWithAnswerFn h (pg .sign (sk,m))
  | _ => True

theorem matches_step (h : Hash) (s : Session sz) (ok : matchesSign r pg sk h s) :
    advance r h s = honest pg sk h s := by
  rcases s with ⟨raw,es⟩
  cases raw with
  | done | ask => rfl
  | sign m k =>
    simp only [matchesSign] at ok
    simp only [advance,honest,ok]

def goodThrough (i : ℕ) :=
  ∀ j < i, matchesSign r pg sk (extend D ∅ f)
    (real pg sk (extend D ∅ f) p t j).1

theorem replay_real (i : ℕ) (ok : goodThrough r t pg sk p f i) :
    replay r t f i = (real pg sk (extend D ∅ f) p t i).1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have prev := ih fun j hj => ok j (Nat.lt_succ_of_lt hj)
    rw [replay,prev]
    unfold real
    rw [walk_step]
    exact matches_step r pg sk _ _ (ok i (Nat.lt_succ_self i))

#print axioms advance_eq
#print axioms replay_eq
#print axioms sessionScan
#print axioms matches_step
#print axioms replay_real
end Exposure
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
