import Uniform2754ImagesPrior
namespace Alias29.U2754.Images.Bank
open Uniform2754.Calls
open Alias29.U2754.Digest (Place)
set_option maxHeartbeats 950000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600

abbrev Child := Fin (131 * 2^120)
structure Pair where
  left : Child
  right : Child
  matched : left.val % 2^19 = right.val % 2^19

def current (p : Pair) (s : Place) := if s.2.2.2.val < 256 then p.left else p.right
def opposite (p : Pair) (s : Place) := if s.2.2.2.val < 256 then p.right else p.left
def high (x : Child) := x.val / 2^19
def markOf (x : Child) : Fin 98791 := ⟨high x / 5 % 98791,Nat.mod_lt _ (by decide)⟩
def mark (p : Pair) : Digest.Mark := fun s _ _ _ _ => markOf (opposite p s)
def topCode (x : Child) : Fin (557*2^80) := ⟨high x / 5 / 98791,by
  unfold high
  have := x.isLt
  omega⟩
def check5 (p : Pair) := (high p.left + high p.right) % 5
def recover (x : Child) (m : Fin 98791) (code : Fin (557*2^80)) (z : ℕ) :=
  (5*(98791*code.val + m.val) + (z + 5 - high x % 5) % 5)*2^19 + x.val % 2^19

theorem restore (p : Pair) (s : Place) :
    recover (current p s) (markOf (opposite p s)) (topCode (opposite p s)) (check5 p) =
      (opposite p s).val := by
  have h := p.matched
  unfold current opposite
  split <;> simp only [recover,markOf,topCode,check5,high] <;> omega

theorem tight : ∃ x : Child, 556*2^80 ≤ (topCode x).val := by
  exact ⟨⟨131*2^120-1,by decide⟩,by decide +kernel⟩
#print axioms restore
#print axioms tight
end Alias29.U2754.Images.Bank
