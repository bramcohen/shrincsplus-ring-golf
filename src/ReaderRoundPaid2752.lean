import ReaderRoundLower2752

/-! Installed paid calls and their opposite-tip values.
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

open Attached.Route (Picked)

def InstalledLower (x : Paid) (l : Layer) (s t : MachineState) (qs : List Query)
    (v : MachineState) : Prop :=
  ∃ xs, Builder x.h l s t xs ∧ LowerCompletion l x.h s t qs v

theorem Entry.installedLower (first : Entry x d w l i u s) :
    ∃ t qs v, InstalledLower x l s t qs v := by
  obtain ⟨t,_,xs,_,build,_,_,_⟩ := buildOne x.h first.req.pc first.req.base first.req.link
  obtain ⟨qs,v,done⟩ := first.completeLower build
  exact ⟨t,qs,v,xs,build,done⟩

theorem InstalledLower.physical (run : InstalledLower x l s t qs v) :
    ∃ xs n k, Prefix image x.h (stop l) s v (n+k) ∧
      TracePrefix x.h (stop l) s t n xs ∧ TracePrefix x.h (stop l) t v k qs ∧
      TracePrefix x.h (stop l) s v (n+k) (xs ++ qs) ∧
      v.pc = resultPC l ∧ (v.getReg .x10 = 0 ∨ v.getReg .x10 = 1) := by
  obtain ⟨xs,build,done⟩ := run
  obtain ⟨i,pre,tr,_⟩ := build.path
  obtain ⟨k,path,trace,pc,flag⟩ := done.physical
  exact ⟨xs,4+i,k,pre.trans path,tr,trace,tr.trans trace,pc,flag⟩

def oppositeWord (l : Layer) (p : Place) (v : MachineState) (pairs : Lower.Pairs) :
    BitVec 128 :=
  let r := Lower.sibling (Attached.lower l) (Attached.Route.row p l) 0 pairs
  v.getMem (r+8) ++ v.getMem r

theorem installedLowerDeterminism
    (first : Entry x d w l i u s) (second : Entry y d' w' l j c a)
    (run : InstalledLower x l s t qs v) (other : InstalledLower y l a b rs z)
    (address : addr (judgeIndex l) x.p = addr (judgeIndex l) y.p)
    (tri : SameTriples l t b) (target : readTarget s = readTarget a)
    (common : ∀ q ∈ qs, q ∈ rs → x.h q = y.h q) :
    qs = rs ∧ SameReturn l v z ∧
      (v.getReg .x10 = 1 → ∀ p : Place, ∃ pairs,
        Picked p l pairs v ∧ Picked p l pairs z ∧
        oppositeWord l p v pairs = oppositeWord l p z pairs) := by
  obtain ⟨_,left,done⟩ := run
  obtain ⟨_,right,done'⟩ := other
  obtain ⟨trace,ret⟩ :=
    lowerRoundDeterminism first second left right address tri target done done' common
  refine ⟨trace,ret,?_⟩
  intro hit p
  obtain ⟨pairs,one,two,cells⟩ := ret.2 hit p
  refine ⟨pairs,one,two,?_⟩
  simp only [oppositeWord,cells.hi,cells.lo]

#print axioms Entry.installedLower
#print axioms InstalledLower.physical
#print axioms installedLowerDeterminism
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
