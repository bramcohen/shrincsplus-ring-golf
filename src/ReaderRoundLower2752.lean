import ReaderRoundEntry2752

/-! ReaderRowsLog2752 Lemma 3.3 on the three lower paid calls.
See ReaderRounds2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route.LowerCall (parent Safe)
open Alias29.U2752.LogHeap.Logical (Inputs leaves source Side)
open Alias29.U2752.LogHeap.Logical.Traverse (treeNumber judgeIndex BuiltCall builtCall
  SharedAnswers SameReturn)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (digit upperDigits)
open Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {x y : Paid} {s t u v a b c z d w d' w' : MachineState} {l : Layer}
    {i j : ℕ} {h g : Hash} {qs rs xs ys : List Query} {p q : Place}

theorem seekSide {I J : Inputs} {r r' : MachineState}
    (first : Entry x d w l i u s) (second : Entry y d' w' l j c a)
    (left : SeekEntry l I s t r) (right : SeekEntry l J a b r')
    (address : addr (judgeIndex l) x.p = addr (judgeIndex l) y.p)
    (target : readTarget s = readTarget a) : Side l r r' := by
  obtain ⟨_,digitEq,upperEq⟩ := addressParts address
  have safe : Safe 0x18f0 := by unfold Safe; decide
  constructor
  · apply BitVec.eq_of_toNat_eq
    exact (first.callbackDigit left.frame).trans
      (digitEq.trans (second.callbackDigit right.frame).symm)
  · apply BitVec.eq_of_toNat_eq
    exact (first.callbackUpper left.frame).trans
      (upperEq.trans (second.callbackUpper right.frame).symm)
  · rw [left.frame _ safe,right.frame _ safe]
    exact BitVec.eq_of_toNat_eq target
  · rw [left.pad,right.pad,first.req.pad,second.req.pad]
  · apply BitVec.eq_of_toNat_eq
    exact left.credit.trans right.credit.symm

theorem lowerRoundDeterminism
    (first : Entry x d w l i u s) (second : Entry y d' w' l j c a)
    (left : Builder h l s t xs) (right : Builder g l a b ys)
    (address : addr (judgeIndex l) x.p = addr (judgeIndex l) y.p)
    (tri : SameTriples l t b) (target : readTarget s = readTarget a)
    (run : LowerCompletion l h s t qs v) (other : LowerCompletion l g a b rs z)
    (common : ∀ q ∈ qs, q ∈ rs → h q = g q) :
    qs = rs ∧ SameReturn l v z := by
  have eq := liveEqual first second left right address tri
  unfold LowerCompletion at run other
  rw [← eq] at other
  obtain ⟨_,_,_,_,_,ready,done⟩ := run
  obtain ⟨_,_,_,_,_,ready',done'⟩ := other
  exact done.sync done' (seekSide first second ready ready' address target) common

theorem lowerCylinder (first : Entry x d w l i u s) (second : Entry y d' w' l j c a)
    (left : Builder h l s t xs) (right : Builder g l a b ys)
    (address : addr (judgeIndex l) x.p = addr (judgeIndex l) y.p)
    (tri : SameTriples l t b) (target : readTarget s = readTarget a)
    (run : LowerCompletion l h s t qs v) (other : LowerCompletion l g a b rs z)
    (one : v.getReg .x10 = 1) (zero : z.getReg .x10 = 0) :
    ¬ ∃ f : Hash, (∀ q ∈ qs, f q = h q) ∧ (∀ q ∈ rs, f q = g q) := by
  rintro ⟨f,agree,agree'⟩
  have same := (lowerRoundDeterminism first second left right address tri target run other
    (fun q hx hy => (agree q hx).symm.trans (agree' q hy))).2.1
  exact absurd (one.symm.trans (same.trans zero)) (by decide)

#print axioms seekSide
#print axioms lowerRoundDeterminism
#print axioms lowerCylinder
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
