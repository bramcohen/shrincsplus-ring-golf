import Uniform2754ImagesSibling
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls
open Alias29.Shortage Alias29.Shortage.Keys
open Alias29.Images.FieldTree.Sr
open Alias29.U2754.Digest (Place)
noncomputable section
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 35000

def gateInput {i : ℕ} (c : Check i) : Hypertree.Input i :=
  ⟨c.t,c.s,c.low,c.range,c.size⟩

def firstInput (c : Check 4) : Request :=
  ⟨c.t,c.s,c.low,c.range,c.size⟩

variable (seed : BitVec 128) (s : Place) (e : Context)
def bottom := firstInput (Family.test 4 0 (by decide) rfl (Family.carry Family.l0 seed s e))
def program : Hypertree.Program where
  first := gateInput (Family.test 0 1 (by decide) rfl (Family.carry Family.l1 seed s.2 e))
  second _ := gateInput (Family.test 1 2 (by decide) rfl (Family.carry Family.l2 seed s.2.2 e))
  third _ _ := gateInput (Family.test 2 3 (by decide) rfl (Family.carry Family.l3 seed s.2.2.2 e))

theorem same_gates (x : Input book) :
    bottom seed s (context x) = bottom seed s x.1 ∧
    program seed s (context x) = program seed s x.1 := by
  unfold bottom program
  rw [sibling,sibling,sibling,sibling] <;> exact ⟨rfl,rfl⟩

theorem accepted {i l : ℕ} (hl : l ≤ 3) (he : Alias29.SearchCost.layer i = l)
    (t : ℕ) (v : Ans) :
    let c := Family.test i l hl he t
    (accU (skipOK l) l c.t).ok v = true ↔ (gateInput c).good v = true := by
  intro c
  unfold Hypertree.Input.good
  rw [he]
  exact Family.ok_iff hl c.t v

theorem accepted_bottom (v : Ans) :
    (accU (skipOK 0) 0 (bottom seed s e).t).ok v = true ↔
      (bottom seed s e).good v = true :=
  Family.ok_iff (by decide : 0 ≤ 3) _ v

#print axioms same_gates
#print axioms accepted
#print axioms accepted_bottom
end
end Alias29.U2754.Images.Bank
