import HeavyDigitProduct2752
import HeavyInventory2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Packed

def index (w c r : ℕ) := w*(w-1-c)+(w-1-r)

theorem index_step {w c r : ℕ} (le : c+r+1 < w) :
    w ≤ index w c r ∧ index w c r - 1 = index w c (r+1) ∧
    index w c r - w = index w (c+1) r := by
  unfold index
  rw [show w-1-c = w-1-(c+1)+1 by omega, Nat.mul_succ]
  omega

def Mix.lane (m : Mix) : Lane := ⟨m.a/2048, m.c/2048, m.b/2048⟩

def Represents (B w D x : ℕ) (F : ℕ → ℕ → ℚ) :=
  ∀ c r, c+r < w → (digit B x (index w c r) : ℚ) = D * F c r

theorem fold_digit {B w D u x : ℕ} {F : ℕ → ℕ → ℚ} (pos : 0 < B)
    (bound : Bounded B x u) (rep : Represents B w D x F)
    (xs : List Mix) (ok : ∀ m ∈ xs, m.small) (fit : u*4096^xs.length < B)
    (c r : ℕ) (le : c+r+xs.length < w) :
    (digit B (Mix.product B w xs * x) (index w c r) : ℚ) =
      D * 2048^xs.length * applyLanes id F (xs.map Mix.lane) c r := by
  induction xs generalizing c r with
  | nil => simpa [Mix.product,applyLanes] using rep c r (by simpa using le)
  | cons m xs ih =>
    rw [List.length_cons,pow_succ,← mul_assoc] at fit
    rw [List.length_cons] at le
    have tail : u*4096^xs.length < B := by omega
    have good : ∀ a ∈ xs, a.small := fun a ha => ok a (List.mem_cons_of_mem _ ha)
    obtain ⟨hw,hr,hc⟩ := index_step (w:=w) (c:=c) (r:=r) (by omega)
    have eq := (Mix.multiply (w:=w) pos (ok m (by simp))
      (Mix.bounded_product w pos bound xs good tail) fit).2 _ hw (by omega)
    rw [show Mix.product B w (m::xs) * x =
        Mix.factor B w m * (Mix.product B w xs * x) by
          simp only [Mix.product,List.map_cons,List.prod_cons,mul_assoc],
      eq,hr,hc,Mix.combine,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
      ih good tail c r (by omega), ih good tail c (r+1) (by omega),
      ih good tail (c+1) r (by omega),List.map_cons,List.length_cons,pow_succ,applyLanes]
    simp only [id_eq,Mix.lane]
    ring

#print axioms index_step
#print axioms fold_digit
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
