import ReaderRoundResult2752

/-! Canonical installed inputs, indexed by the live array only. See ReaderRounds2752.md. -/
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

def liveInputs (l : Layer) (t : MachineState) : Inputs :=
  ⟨fun f k => if f < leaves l ∧ k < 9 then t.getMem (source f k) else 0,
    t.getMem 0xb2008⟩

def SameTriples (l : Layer) (t b : MachineState) : Prop :=
  ∀ f, f < leaves l → ∀ k, k < 9 → t.getMem (source f k) = b.getMem (source f k)

theorem liveShared (build : Builder h l s t xs) : Shared l (liveInputs l t) t := by
  obtain ⟨_,_,built⟩ := build.cut
  refine ⟨rfl,fun f hf k hk => ?_,?_⟩
  · simp only [liveInputs,if_pos (And.intro hf hk)]
  · intro f hf k hk
    have lt : k < 9 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      omega
    simp only [liveInputs,if_pos (And.intro hf lt)]
    exact flags built hf hk

theorem addressParts (same : addr (judgeIndex l) p = addr (judgeIndex l) q) :
    treeNumber p l = treeNumber q l ∧ digit p (parentDigit l) = digit q (parentDigit l) ∧
      upperDigits p (parentDigit l) = upperDigits q (parentDigit l) := by
  cases l <;> simp only [judgeIndex,addr] at same
  all_goals
    injection same with eq
    simp only [treeNumber,parentDigit,judgeIndex,digit,upperDigits,eq,and_self]

theorem liveEqual (first : Entry x d w l i u s) (second : Entry y d' w' l j c a)
    (left : Builder h l s t xs) (right : Builder g l a b ys)
    (address : addr (judgeIndex l) x.p = addr (judgeIndex l) y.p)
    (tri : SameTriples l t b) : liveInputs l t = liveInputs l b := by
  have tree : t.getMem 0xb2008 = b.getMem 0xb2008 := by
    rw [left.tree,right.tree]
    apply BitVec.eq_of_toNat_eq
    rw [first.physicalTree,second.physicalTree]
    exact (addressParts address).1
  unfold liveInputs
  rw [tree]
  congr 1
  funext f k
  split
  next live => exact tri f live.1 k live.2
  next => rfl

def LowerCompletion (l : Layer) (h : Hash) (s t : MachineState)
    (qs : List Query) (v : MachineState) : Prop :=
  BuiltCall l (liveInputs l t) h s t qs v

theorem Entry.completeLower (first : Entry x d w l i u s) (build : Builder h l s t xs) :
    ∃ qs v, LowerCompletion l h s t qs v :=
  builtCall x.p build (liveShared build) first.counts first.req.pad

theorem LowerCompletion.physical (run : LowerCompletion l h s t qs v) :
    ∃ n, Prefix image h (stop l) t v n ∧ TracePrefix h (stop l) t v n qs ∧
      v.pc = resultPC l ∧ (v.getReg .x10 = 0 ∨ v.getReg .x10 = 1) :=
  BuiltCall.physical run

#print axioms liveShared
#print axioms addressParts
#print axioms liveEqual
#print axioms Entry.completeLower
#print axioms LowerCompletion.physical
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
