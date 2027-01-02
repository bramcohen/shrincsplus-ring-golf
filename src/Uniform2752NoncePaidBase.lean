import ReaderPaidCylinder2752
import ReaderTopCylinder2752

/-! NoncePaidBase2752. -/
namespace Uniform2752.Reader.PaidCylinder
open ShrincsGolf Alias29.Shortage (Ans)
open Alias29.U2752 (legacy2752)
open Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry)
open Alias29.U2752.Top (fullPass)
open Alias29.U2752.Top.Mem.SignerHeap (inputLeaves)
open RiscvZkvm.Rv64
open Uniform2752.Asked (calls)
open Uniform2752.Reuse.Mask (layoutDeep UpperFacts OwnerFacts)
open Uniform2752.Reuse.Mask.LogRows
open Uniform2752.Reader.FocusedOwner (E focus)
open Uniform2752.Reader.Prep.Measure
open Uniform2752.Digest (Place)
open Short2755.Primary.RootGame.FitsCert (Tail Branch)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
attribute [local irreducible] layoutDeep _root_.Alias29.U2754.Images.Bank.book

variable {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)

def paidBase : Calls D where
  ht3 := topCyl hb
  ht2 d := paidLayer (0,0,0,d) .ht2
  ht1 s := paidLayer (0,0,s) .ht1
  ht0 b := paidLayer (0,b) .ht0
  ownerExitOne p c v := Owner.first Owner.zeroExit
    (Owner.extend p (focus E p v)) (focusedEntry input p c)

theorem paidBase_fixed :
    paidFocusedCalls (paidBase hb input) input = paidBase hb input := rfl

theorem paidBase_of_top (C : Calls D) (h : C.ht3 = topCyl hb) :
    paidFocusedCalls C input = paidBase hb input := by
  unfold paidFocusedCalls
  change { paidBase hb input with ht3 := C.ht3 } = paidBase hb input
  rw [h] <;> rfl

theorem paidBase_unique (C : Calls D) (h : C.ht3 = topCyl hb)
    (fixed : paidFocusedCalls C input = C) : C = paidBase hb input :=
  fixed.symm.trans (paidBase_of_top hb input C h)

theorem paidBase_covers (t : Tri 3)
    {x : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Paid} {d w : MachineState} (launch : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Launch x d w)
    (tagged : inputLeaves x.h x.sk = scanInput t)
    (v : J_HT3 D → Ans)
    (agree : ∀ j : J_HT3 D, j.val.val ∈ calls x.h (fullPass (scanInput t)) →
      v j = x.h j.val.val) :
    ∃ b, ((paidBase hb input).ht3 t).select v = some b ∧
      (w.getMem 0x18f0).toNat = (b x.p.2.2.2).val % 55304 :=
  top_covers hb t launch tagged v agree

theorem paidBase_visits : PaidVisits (paidBase hb input) :=
  paidFocusedCalls_visits (paidBase hb input) input

def paidBase_ft
    (t : Fin 412) (x : D → Ans) :
    UpperFacts (Ut₀ hb (paidBase hb input)) t x 3 :=
  reader_ft hb (paidBase hb input) input t x

def paidBase_fs
    (s : Tail) (x : D → Ans) :
    UpperFacts (Us₀ hb (paidBase hb input)) s x 2 :=
  reader_fs hb (paidBase hb input) input s x

def paidBase_fb
    (b : Branch) (x : D → Ans) :
    UpperFacts (Ub₀ hb (paidBase hb input)) b x 1 :=
  reader_fb hb (paidBase hb input) input b x

def paidBase_fo
    (p : Place) (x : D → Ans) :
    OwnerFacts (Uo₀ hb (paidBase hb input)) p x :=
  reader_fo hb (paidBase hb input) input p x

#print axioms paidBase_fixed
#print axioms paidBase_of_top
#print axioms paidBase_unique
#print axioms paidBase_covers
#print axioms paidBase_visits
#print axioms paidBase_ft
#print axioms paidBase_fs
#print axioms paidBase_fb
#print axioms paidBase_fo
end
end Uniform2752.Reader.PaidCylinder
