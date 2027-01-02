import Alias29ColumnReply
import Uniform2754TransportBottomDriverOuterRetry
import Alias29ColumnSplit
import Uniform2754TransportBottomDriverOuterRead
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option exponentiation.threshold 550
set_option maxHeartbeats 700000
set_option maxRecDepth 1500
section
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open ShrincsGolf (Message)
open Projection
namespace Fresh

open _root_.Alias29.Contest ShrincsGolf
attribute [local irreducible] frame msg

def imageEquiv {A B : Type} [Fintype A] [DecidableEq B] (f : A → B) (hi : Function.Injective f) :
    A ≃ ↥(univ.image f) :=
  Equiv.ofBijective (fun x => ⟨f x,mem_image.mpr ⟨x,mem_univ x,rfl⟩⟩) <| by
    constructor
    · intro x y eq
      exact hi (congrArg Subtype.val eq)
    · rintro ⟨q,h⟩
      obtain ⟨z,_,e⟩ := mem_image.mp h
      exact ⟨z,Subtype.ext e⟩
#print axioms imageEquiv
end Fresh
end

section
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open ShrincsGolf (Message)
open Projection
namespace Fresh

open _root_.Alias29.Contest ShrincsGolf
attribute [local irreducible] frame msg

def locate (z : Message × Salt) := msg z.2 z.1
theorem locate_inj : Function.Injective locate := by
  rintro ⟨m,r⟩ ⟨l,s⟩ eq
  have h := msg_inj (show msg r m = msg s l from eq)
  exact Prod.ext h.2 h.1
def frames : Finset Query := univ.image locate
def address : Message × Salt ≃ ↥frames := imageEquiv locate locate_inj
def rowEquiv : (↥frames → BitVec 256) ≃ Rows :=
  (Equiv.arrowCongr address.symm BitVec.equivFin.toEquiv).trans (Equiv.curry Message Salt Answer)
def readRows (g : Hash) : Rows := fun m r => (g (address (m,r)).val).toFin
def combined (fib : FibTab) (H : DigTab) : Rows :=
  fun m r => (fib ((r,m),H (r,m))).toFin

#print axioms rowEquiv
end Fresh
end

open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open ShrincsGolf (Message)
open Projection
namespace Fresh

open _root_.Alias29.Contest ShrincsGolf
attribute [local irreducible] frame msg frames



section
def mapRows {D : Type} (a : Message × Salt ≃ D) : (D → BitVec 256) ≃ Rows :=
  (Equiv.arrowCongr a.symm BitVec.equivFin.toEquiv).trans (Equiv.curry Message Salt Answer)
def readWith (D : Finset Query) (a : Message × Salt ≃ ↥D) (g : Hash) : Rows :=
  fun m r => (g (a (m,r)).val).toFin
theorem raw_read (D : Finset Query) (a : Message × Salt ≃ ↥D) (x : ↥D → BitVec 256) :
    readWith D a (extend D ∅ x) = mapRows a x := by
  funext m r
  have step : mapRows a x m r = (x (a (m,r))).toFin := rfl
  rw [step,readWith,value]
end

theorem combined_read (D : Finset Query) (a : Message × Salt ≃ ↥D)
    (e : ∀ m r, frame (a (m,r)).val = some (r,m)) (g : Hash) (fib : FibTab) (H : DigTab) :
    readWith D a (mergeH g fib H) = combined fib H := by
  funext m r
  rw [readWith,combined,rawReply g fib H (a (m,r)).val (e m r)]
end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
