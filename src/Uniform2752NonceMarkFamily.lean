import Uniform2752NonceMarkBill
import Uniform2752ReaderBill
import Uniform2752ReaderPanels

/-! NonceMarkCapacity2752. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open _root_.Alias29.U2754.Digest (Answer)
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)


open _root_.Alias29.Contest (Programs)
open _root_.Alias29.U2752 (images2752)
open ReaderService
namespace ReaderLeaf
variable (p : ReaderLeaf) (pg : Programs images2752.sizes)
    (a : ShrincsGolf.Adversary images2752.sizes) (q : ℕ)
    (g : Game Answer) (u : ReaderAtom q)

open ReaderService.MarkCapacity

variable {I B : Type} (P : B → ReaderLeaf) (tag : I → B)
    (game : I → Game Answer) (atom : I → ReaderAtom q)
    (need : I → Prop) (r : B × DeskKey → Fin 14)

def missing (i : I) : Prop :=
  need i ∧ ¬ signal (game i) (((P (tag i)).paidTag pg a q).terminalCore (game i) (atom i))

def markEdge (i : {i // missing pg a q P tag game atom need i}) (k : B × DeskKey)
    (w : Uniform2754.Menu.Answer) : Prop :=
  k.1 = tag i.val ∧ (P (tag i.val)).eligibleAnswer pg a q (game i.val) (atom i.val)
    (fun z => r (tag i.val,z)) k.2 w

def assigned (T : Target (B × DeskKey)) (b : B) : ReaderLeaf :=
  (P b).assign (fun k => r (b,k)) (fun k => T (b,k))

theorem coverage_iff (T : Target (B × DeskKey)) (fit : Admissible r T) :
    (∀ i, need i → ((assigned P r T (tag i)).paidTag pg a q).marked (game i) (atom i)) ↔
      Covers (markEdge pg a q P tag game atom need r) T := by
  have hit (i : I) :
      ((assigned P r T (tag i)).paidTag pg a q).marked (game i) (atom i) ↔
        signal (game i) (((P (tag i)).paidTag pg a q).terminalCore (game i) (atom i)) ∨
        ∃ k w, (P (tag i)).eligibleAnswer pg a q (game i) (atom i)
          (fun z => r (tag i,z)) k w ∧ T (tag i,k) w :=
    mark_iff (P (tag i)) pg a q (game i) (atom i)
      (fun z => r (tag i,z)) (fun z => T (tag i,z)) (fun z => fit (tag i,z))
  constructor
  · intro all i
    obtain ⟨k,w,e,t⟩ := ((hit i.val).mp (all i.val i.property.1)).resolve_left i.property.2
    exact ⟨(tag i.val,k),w,⟨rfl,e⟩,t⟩
  · intro cov i n
    apply (hit i).mpr
    by_cases sig : signal (game i) (((P (tag i)).paidTag pg a q).terminalCore (game i) (atom i))
    · exact Or.inl sig
    · obtain ⟨⟨b,k⟩,w,⟨eq,e⟩,t⟩ := cov ⟨i,n,sig⟩
      change b = tag i at eq
      subst b
      exact Or.inr ⟨k,w,e,t⟩

theorem mark_feasible_iff :
    (∃ T, Admissible r T ∧ ∀ i, need i →
      ((assigned P r T (tag i)).paidTag pg a q).marked (game i) (atom i)) ↔
      Allocation r (markEdge pg a q P tag game atom need r) := by
  rw [allocation_iff]
  exact exists_congr fun T => and_congr_right fun fit =>
    coverage_iff pg a q P tag game atom need r T fit

#print axioms coverage_iff
#print axioms mark_feasible_iff
end ReaderLeaf
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
