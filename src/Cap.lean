import Geometry
namespace LocalComparison
-- Split the top prefix into 2 or 4 slabs of size 2048, then
-- each slab contributes at most one preimage of any residue.
theorem injSlab (k x y : ℕ) (hx : x < 2048) (hy : y < 2048)
    (eq : (2048*k+x)%2049 = (2048*k+y)%2049) : x = y := by
  omega

def cap (p : ℕ → ℚ) := ∀ x < 2049, p x ≤ (1:ℚ)/2048
def push (p : ℕ → ℚ) (y : ℕ) := (p (y/2) + p ((y+2049)/2))/2

theorem fibers (x b y : ℕ) (hx : x < 2049) (hb : b < 2) (hy : y < 2049) :
    (2*x+b)%2049 = y ↔ (x = y/2 ∧ b = y%2) ∨
      (x = (y+2049)/2 ∧ b = (y+2049)%2) := by
  by_cases e : 2*x+b < 2049
  · rw [Nat.mod_eq_of_lt e]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem pushCap {p : ℕ → ℚ} (h : cap p) : cap (push p) := by
  intro y hy
  unfold push
  linarith [h (y/2) (by omega),h ((y+2049)/2) (by omega)]

-- A history may discard mass. Do not normalize what remains.
theorem restrictCap {p q : ℕ → ℚ} (h : cap p) (g : ∀ x < 2049, q x ≤ p x) : cap q :=
  fun x hx => (g x hx).trans (h x hx)

theorem roundsCap (p : ℕ → ℕ → ℚ) (h : cap (p 0))
    (g : ∀ i x, x < 2049 → p (i+1) x ≤ push (p i) x) (n : ℕ) : cap (p n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact restrictCap (pushCap ih) (g n)

theorem stripCap {p : ℕ → ℚ} (h : cap p) (r : ℕ) (hr : r < 2) (j : ℕ) (hj : j < 8) :
    p ((2049*r+j)/2)/2 ≤ 1/4096 := by
  linarith [h ((2049*r+j)/2) (by omega)]

#print axioms injSlab
#print axioms fibers
#print axioms roundsCap
#print axioms stripCap
end LocalComparison

namespace LocalComparison
theorem compare2048 (p : ℕ → ℕ → ℚ) (h : cap (p 0))
    (g : ∀ i x, x < 2049 → p (i+1) x ≤ push (p i) x) (n : ℕ)
    (a : ℚ) (c b : ℕ → ℚ)
    (hc : ∀ j < 8, a ≤ c j) (hb : ∀ j < 8, a ≤ b j) :
    a + (∑ j ∈ Finset.range 8, (p n (j/2)/2 * (c j-a) +
        p n ((2049+j)/2)/2 * (b j-a))) + 6*gain a b/4096 ≤ ref a c b := by
  have hn := roundsCap p h g n
  apply capped a c b (fun j => p n (j/2)/2) (fun j => p n ((2049+j)/2)/2) hc hb
  · simpa using stripCap hn 0 (by decide)
  · simpa using stripCap hn 1 (by decide)
#print axioms compare2048
end LocalComparison
