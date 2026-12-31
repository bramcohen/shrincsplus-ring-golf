import VerifierReferenceChildren

/-! Suffix induction with a bounded table. See SignLogLinkedColumns2752. -/
namespace Alias29.U2752.Verifier.Reference.Selected
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
open Uniform2752.CountScreen hiding row
open Uniform2752.Digest (Accepted)
open Uniform2753.CountScreen (Row)
open PairWrite (Ends)
open FoldRound (Node)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {h : Hash} {a : Accepted} {k l : Fin 4} {w : Wire.Sig2752 k}
  {v : Draw.Entry l.val} {i : Fin 9} {xs Y : Ends} {st n : ℕ} {x z : Node}

def Agree (n : ℕ) (xs Y : Ends) := ∀ j, j < n → xs j = Y j

def PlainRun (h : Hash) (q : ChainDigit.Address) : ℕ → ℕ → Node → Node → Prop
  | _, 0, x, z => x = z
  | st, n+1, x, z => PlainRun h q (st+1) n (ChainDigit.advance (h (q.query st x))) z

theorem PlainRun.run {q : ChainDigit.Address} (f : PlainRun h q st n x z) :
    evalWithAnswerFn h (ChainDigit.ideal q st n x) = z := by
  induction n generalizing st x with
  | zero =>
    rw [ChainDigit.ideal,evalWithAnswerFn_pure]
    exact f
  | succ n ih =>
    change PlainRun h q (st+1) n (ChainDigit.advance (h (q.query st x))) z at f
    rw [ChainDigit.ideal,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery]
    exact ih f

theorem Agree.pair (e : Agree (PairWrite.need l i) xs Y) (n : ℕ) :
    Absorb.pair l xs ((layer l.val).schedule i n) =
      Absorb.pair l Y ((layer l.val).schedule i n) := by
  let b := (layer l.val).schedule i n
  have len := PairWrite.used_mono (PairWrite.oddRow l)
    (show b+1 ≤ PairWrite.slots l i from Absorb.schedule l i n)
  rw [← PairWrite.used_next,(PairWrite.active l i).2.2.1] at len
  let j := PairWrite.used (PairWrite.oddRow l) b
  let pad := PairWrite.padding (PairWrite.oddRow l) b
  change j + PairWrite.takeCount pad ≤ PairWrite.need l i at len
  change (xs j,PairWrite.right xs j pad) = (Y j,PairWrite.right Y j pad)
  unfold PairWrite.takeCount at len
  unfold PairWrite.right
  split_ifs at len ⊢
  · exact Prod.ext (e j (by omega)) rfl
  · exact Prod.ext (e j (by omega)) (e (j+1) (by omega))

def Filled (h : Hash) (l : Fin 4) (i : Fin 9) (Y : Ends) (q : FoldRound.Address) :
    ℕ → ℕ → Node → Node → Prop
  | _, 0, x, z => x = z
  | st, n+1, x, z => Filled h l i Y q (st+1) n
      (FoldRound.result (h (Absorb.query l i Y q st n x))) z

theorem Filled.run {q : FoldRound.Address} (f : Filled h l i Y q st n x z)
    (e : Agree (PairWrite.need l i) xs Y) : Absorb.ideal h l i xs q st n x = z := by
  induction n generalizing st x with
  | zero =>
    rw [Absorb.ideal_zero]
    exact f
  | succ n ih =>
    change Filled h l i Y q (st+1) n
      (FoldRound.result (h (Absorb.query l i Y q st n x))) z at f
    rw [Absorb.ideal_step,Absorb.query,e.pair n]
    exact ih f

#print axioms PlainRun.run
#print axioms Agree.pair
#print axioms Filled.run
end Alias29.U2752.Verifier.Reference.Selected
