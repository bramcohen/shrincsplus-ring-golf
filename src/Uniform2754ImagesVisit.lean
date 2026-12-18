import Uniform2754ImagesGates
import Uniform2754ImagesEnvironment
namespace Alias29.U2754.Images.Bank
open Uniform2754.Calls
open Finset BigOperators
open Uniform2754.Calls.Hypertree (Policy Path TopTable State VisitData)
open Alias29.U2754.Digest (Place Answer)
open Uniform2754.Calls.Digest (width)
noncomputable section
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 35000

structure Setup where
  mark : Digest.Mark
  bases : Answer → Place → Wire.Bases
  extra : Answer → Place → ℕ
  budget : ∀ a s, extra a s ≤ Sharp.allowance

variable (seed : BitVec 128) (e : Context) (u : Setup) (defaults : Path)
def task (a : Answer) (s : Place) : VisitData (width s) (owner s) where
  x _ := u.bases a s
  request _ := bottom seed s e
  extra _ := u.extra a s
  upper _ := program seed s e
  previous := Wire.Opening.statefulVisit (width s) (owner s) (fun _ => u.bases a s) (fun _ => bottom seed s e)
  previousFail := Wire.Opening.statefulFail (width s) (owner s) (fun _ => u.bases a s) (fun _ => bottom seed s e)
  saved _ := defaults.1
  available _ _ _ := rfl
  before _ _ _ := rfl
  within _ := u.budget a s

def policy (build : Context → TopTable → Setup) (fallback : Context → Path) :
    Context → Policy Unit owner :=
  fun ctx o _ _ _ => ⟨(build ctx o).mark,task seed ctx (build ctx o) (fallback ctx),
    fun _ _ _ _ => ()⟩

def start (_ : Context) (_ : TopTable) : State Unit :=
  ⟨(),fun _ => ⟨(0,0,0,0),.owner⟩⟩

theorem gates_bound (build : Context → TopTable → Setup) (fallback : Context → Path) (n : ℕ) :
    (𝔼 x,amount (policy seed build fallback) fallback n start (context x) (fields seed x)) <
      (2:ℝ)^16 :=
  contextualSigner (policy seed build fallback) fallback n start seed
#print axioms gates_bound
end
end Alias29.U2754.Images.Bank
