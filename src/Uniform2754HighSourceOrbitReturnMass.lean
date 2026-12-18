import Uniform2754HighSourceOrbitFirstExposure
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
private theorem arithLower (x y z : ℕ) (a : x  ≤  2049-z) (b : y+x=2^11) (c : z ≤ 2049) : z ≤ y+1 := by omega
theorem firstLower (h : ℕ) (he : h=11) (E : Finset Site) (x : Site) :
    E.card  ≤  counts (mark E) h x + 1 := by
  have e := countHits {x} (univ \ E) h
  rw [sum_singleton] at e
  have b := demandBound {x} h (univ \ E) (by omega)
  have w : (univ : Finset Site).card = 2049 := (card_univ.trans (Fintype.card_fin _))
  rw [card_sdiff_of_subset (subset_univ E),w,card_singleton,
    min_eq_left (by rw [he];decide : 1  ≤  (2:ℕ)^h),mul_one,←e] at b
  have m := countAll E h x
  rw [show (2:ℕ)^h = 2^11 by rw [he]] at m
  have u : E.card  ≤  2049 := (card_le_univ _).trans (Fintype.card_fin _).le
  exact arithLower _ _ _ b m u

theorem totalBound (K E : Finset Site) (h m : ℕ) (price : ∀ y,(hits K h y).card ≤ m) :
    (∑ x∈K,counts (mark E) h x)  ≤  E.card*m := by
  rw [countHits]
  have sub : demand K h E ⊆ E.biUnion (hits K h) := by
    intro d hd
    exact mem_biUnion.mpr ⟨_,(mem_filter.mp hd).2,mem_filter.mpr ⟨(mem_filter.mp hd).1,rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=E) fun y _ => price y

theorem widthMono (m q r i : ℕ) : width m q r 1  ≤  width m q r (i+1) := by
  have z := Nat.pow_le_pow_right (by decide : 0<2) (show 1  ≤  i+1 by omega)
  unfold width
  exact min_le_min (min_le_min le_rfl z) (Nat.div_le_div_right
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ z) _))

def fuel (E : Finset Site) (K : Finset Site) (h : ℕ) :=
    ∑ x∈K,counts (mark (univ \ E)) h x
theorem fuelBound (K E : Finset Site) (h m : ℕ) (price : ∀ y,(hits K h y).card ≤ m) :
    K.card*2^h  ≤  fuel E K h + E.card*m := by
  have a := totalBound K E h m price
  have b := sum_congr (Eq.refl K) (fun i _ => countAll E h i)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at b
  unfold fuel
  omega
#print axioms firstLower
#print axioms widthMono
#print axioms fuelBound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
