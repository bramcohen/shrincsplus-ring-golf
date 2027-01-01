import Uniform2752NonceTightTotal
import Uniform2752ReaderBill
import Uniform2752ReaderPanels

/-! NonceTightFees2752. -/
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


variable (cost : I → ℚ)

open Outer.Joint.ExtMeter

def saturated : Prop := ∀ i, missing pg a q P tag game atom need i →
  fullFee pg a q P tag game atom i ≤ cost i

theorem tight_key (ok : rowTest pg a q P tag game atom need r cost)
    (sat : saturated pg a q P tag game atom need cost)
    (i : {i // missing pg a q P tag game atom need i})
    (k : B × DeskKey) (w : Uniform2754.Menu.Answer)
    (e : markEdge pg a q P tag game atom need r i k w) :
    r k = 7 ∧ markEdge pg a q P tag game atom need (fun _ => 7) i k w := by
  obtain ⟨b,key⟩ := k
  obtain ⟨eq,edge⟩ := e
  change b = tag i.val at eq
  subst b
  have tight : fullFee pg a q P tag game atom i.val ≤
      totalAt pg a q P tag game atom r i.val :=
    (sat i.val i.property).trans ((ok.2.1 i.val).trans
      (le_of_eq (total_paid pg a q P tag game atom r i.val)))
  have t := tight_edge ((P (tag i.val)).stream pg a q (game i.val) (atom i.val))
    (fun z => r (tag i.val,z)) (P (tag i.val)).desk (atom i.val).2.2
    (fun z => ok.1 (tag i.val,z)) tight (k := key) (w := w) edge
  exact ⟨t.1,rfl,t.2⟩

theorem tight_allocation (ok : rowTest pg a q P tag game atom need r cost)
    (sat : saturated pg a q P tag game atom need cost) :
    Allocation (fun _ => 7) (markEdge pg a q P tag game atom need (fun _ => 7)) := by
  obtain ⟨f,e,cap⟩ := ok.2.2
  have t (i : {i // missing pg a q P tag game atom need i}) :=
    tight_key pg a q P tag game atom need r cost ok sat i
      (f i).1 (f i).2 (e i)
  refine ⟨f,fun i => (t i).2,?_⟩
  intro k
  by_cases eq : r k = 7
  · have b := cap k
    rw [eq] at b
    exact b
  · apply (FitsRow.empty 7).subset (q := selected f k)
    rintro w ⟨i,h⟩
    have b := (t i).1
    rw [h] at b
    exact eq b

#print axioms tight_key
#print axioms tight_allocation
end ReaderLeaf
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
