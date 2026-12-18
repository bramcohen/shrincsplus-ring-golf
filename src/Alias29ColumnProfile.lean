import Alias29ColumnModelScan
import Alias29SrWire
namespace Alias29.Shortage.Replay
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
def compatible : Tr → Shp → Bool
  | .tip m, .tip n => m == n
  | .join a b l r, .join x y u v => (a == x && b == y) && (compatible l u && compatible r v)
  | _, _ => false
theorem compatible_shape (t : Tr) (s : Shp) (p : compatible t s = true) : shp t = s := by
  induction t generalizing s with
  | tip m =>
    cases s <;> simp [compatible,shp] at p ⊢
    exact p
  | join a b l r ihl ihr =>
    cases s with
    | tip => contradiction
    | join x y u v =>
      simp only [compatible,Bool.and_eq_true,beq_iff_eq] at p
      rw [shp,p.1.1,p.1.2,ihl _ p.2.1,ihr _ p.2.2]
def branch : Tr → Bool
  | .tip _ => false
  | .join .. => true
def layout : Tr → Bool
  | .join 19 _ l r => branch l && branch r
  | _ => false
theorem profile : shp (htShape 3) = tr 3 :=
  compatible_shape _ _ (by decide +kernel)
theorem profile_ok : layout (htShape 3) = true := by decide +kernel
#print axioms profile
end Alias29.Shortage.Replay
