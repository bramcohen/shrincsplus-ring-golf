import TrioFibres
namespace Short2755.Primary.Trio.Joint
open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def aligned (y z : ℕ) := z%256 = y%256 ∧ z ≠ y
instance (y z : ℕ) : Decidable (aligned y z) := by unfold aligned; infer_instance
def area (x L y : ℕ) :=
  (range L).filter fun u => aligned y ((x+u)%2049)

-- The original cyclic separation claim fails even away from the three
-- target exceptions. Both positions are nonexact aliases of child 256.
theorem twoClose : (area 2048 2 256).card = 2 := by decide +kernel

-- An interval of length 256 may straddle the seam. Split by the
-- parity of the 2049-wide period to count at most twice per interval.
theorem short (x L y : ℕ) : (area x L y).card ≤ (L+255)/256 * 2 := by
  have h : (area x L y).card ≤ ((range ((L+255)/256)) ×ˢ (range 2)).card := by
    apply card_le_card_of_injOn (fun i => (i/256, ((x+i)/2049)%2))
    · intro i hi
      simp only [mem_coe,area,mem_filter,mem_range,mem_product] at hi ⊢
      omega
    · intro i hi j hj e
      have u : i/256 = j/256 ∧ ((x+i)/2049)%2 = ((x+j)/2049)%2 := Prod.mk.inj e
      have same : (x+i)/2049 = (x+j)/2049 := by omega
      have p := (mem_filter.mp hi).2
      have q := (mem_filter.mp hj).2
      unfold aligned at p q
      omega
  rwa [card_product,card_range,card_range] at h

-- There are at most eight nonexact aliases. Skip the target's own slot.
def index (y z : ℕ) := if z<y then z/256 else z/256-1
theorem long (x L y : ℕ) (hy : y < 2049) : (area x L y).card ≤ (L+2048)/2049 * 8 := by
  have h : (area x L y).card ≤ ((range ((L+2048)/2049)) ×ˢ (range 8)).card := by
    apply card_le_card_of_injOn (fun i => (i/2049,index y ((x+i)%2049)))
    · intro i hi
      obtain ⟨hh,p⟩ := mem_filter.mp hi
      unfold aligned at p
      simp only [mem_coe,mem_range,mem_product,index] at hh ⊢
      split <;> omega
    · intro i hi j hj e
      have u : i/2049 = j/2049 ∧ index y ((x+i)%2049) = index y ((x+j)%2049) := Prod.mk.inj e
      have p := (mem_filter.mp hi).2
      have q := (mem_filter.mp hj).2
      unfold aligned at p q
      unfold index at u
      split_ifs at u <;> omega
  rwa [card_product,card_range,card_range] at h

-- For ordinary y only, no nonexact aligned position lies within
-- 255 of the target, although two aliases can be adjacent to each other.
theorem spacing {y z : ℕ} (hy : 0 < y ∧ y < 2048) (hz : z < 2049) (h : aligned y z) :
    256 ≤ ((z:ℤ)-y)%2049 ∧ ((z:ℤ)-y)%2049 ≤ 1793 := by
  unfold aligned at h
  have v : -7 ≤ (z:ℤ)/256-y/256 ∧ (z:ℤ)/256-y/256 ≤ 7 := by omega
  have w : (z:ℤ)/256-y/256 < 0 ∨ 0 < (z:ℤ)/256-y/256 := by omega
  have e : ((z:ℤ)-y)/2049 = 0 ∨ ((z:ℤ)-y)/2049 = -1 := by omega
  rcases e with e|e <;> rcases w with w|w <;> omega

theorem endpoint (x y : ℕ) (hy : 0 < y ∧ y < 2048)
    (δ e v : ℤ) (hd : δ=1 ∨ δ= -1) (he : -1 ≤ e ∧ e ≤ 1) (hv : 0 ≤ v ∧ v < 128)
    (eq : ((x:ℤ)-y)%2049 = (δ*128+e-v)%2049) :
    (area x 128 y).card ≤ 1 := by
  have tight (u : ℕ) (hu : u ∈ area x 128 y) : u = if δ=1 then 127 else 0 := by
    obtain ⟨h,ha⟩ := mem_filter.mp hu
    have t := spacing hy (Nat.mod_lt _ (by decide)) ha
    rw [mem_range] at h
    have s : (((((x+u)%2049:ℕ):ℤ)-y)%2049) = (δ*128+e-v+u)%2049 := by omega
    rw [s] at t
    split <;> omega
  exact card_le_one.mpr fun i hi j hj => (tight i hi).trans (tight j hj).symm

#print axioms twoClose
#print axioms short
#print axioms long
#print axioms endpoint
end Short2755.Primary.Trio.Joint
