import Uniform2752InteriorHistoryPayment
import Uniform2752InteriorFoldLaw

/-! An exact regrouping of whole trace fibers. History indices may
depend on the original draw. All upper bounds are taken after that
regrouping, so different permitted labelings never cost a supremum. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
variable {k : Fin 3} {q : ℕ} (F : Family k q) (c : Case) (u : Program.Trace State 11)
    {Ω : Type} [Fintype Ω]

def members := (F.toPaths.members selected c).filter fun x => trace c x = u

def parts (code : Desc k q → Bucket q → Ticket → Ω) (z : Ω) (a : Bucket q) (r : Ticket) :=
  ∑ x ∈ members F c u with code x a r = z, F.mass x a r

def portion (code : Desc k q → Bucket q → Ticket → Ω) (z : Ω) :=
  avg (fun a => avg (parts F c u code z a)) * ((16 * 2^k.val : ℚ)^q * 2^200)

theorem sum_parts (code : Desc k q → Bucket q → Ticket → Ω) (a : Bucket q) (r : Ticket) :
    ∑ z, parts F c u code z a r = ∑ x ∈ members F c u, F.mass x a r :=
  sum_fiberwise_of_maps_to (fun x _ => mem_univ (code x a r)) (fun x => F.mass x a r)

theorem sum_portions (code : Desc k q → Bucket q → Ticket → Ω) :
    ∑ z, portion F c u code z = ∑ x ∈ members F c u, fee F x := by
  unfold portion fee price
  rw [← sum_mul,← sum_mul]
  congr 1
  rw [← avg_fsum,← avg_fsum]
  refine congrArg avg (funext fun a => ?_)
  rw [← avg_fsum,← avg_fsum]
  exact congrArg avg (funext fun r => sum_parts F c u code a r)

variable {B : Fin 11 → Type} [∀ i, Fintype (B i)]

def rowWeight (g : Program State) (i : Fin 11) :=
  g.w i.val (vert u.1 u.2 i.castSucc) (u.2 i)

theorem block_product (g : Program State) (w : ∀ i, B i → ℚ)
    (pos : ∀ i t, 0 ≤ w i t)
    (localBound : ∀ i, ∑ t, w i t ≤ rowWeight u g i) :
    (∑ z : ∀ i, B i, ∏ i, w i (z i)) ≤ pathW g.w 0 u.1 u.2 := by
  rw [← Fintype.prod_sum]
  simp only [pathW,Nat.zero_add]
  exact prod_le_prod (fun i _ => sum_nonneg (fun t _ => pos i t)) (fun i _ => localBound i)

/-- Sum over initial labels, guard orders and all histories associated
with a fixed tuple of block choices before using the product bound. -/
theorem fiber_payment (g : Program State)
    (code : Desc k q → Bucket q → Ticket → Ω) (block : Ω → ∀ i, B i)
    (w : ∀ i, B i → ℚ) (pos : ∀ i t, 0 ≤ w i t)
    (localBound : ∀ i, ∑ t, w i t ≤ rowWeight u g i)
    (external : 0 ≤ g.init u.1 * g.guard (vert u.1 u.2 (Fin.last 11)))
    (grouped : ∀ z, ∑ j with block j = z, portion F c u code j ≤
      (g.init u.1 * g.guard (vert u.1 u.2 (Fin.last 11))) * ∏ i, w i (z i)) :
    (∑ x ∈ members F c u, fee F x) ≤ g.product u := by
  rw [← sum_portions F c u code,
    ← sum_fiberwise_of_maps_to (fun j _ => mem_univ (block j))]
  refine (sum_le_sum fun z _ => grouped z).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (block_product u g w pos localBound) external).trans_eq
    (by unfold Program.product; ring)

#print axioms sum_parts
#print axioms sum_portions
#print axioms block_product
#print axioms fiber_payment
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
