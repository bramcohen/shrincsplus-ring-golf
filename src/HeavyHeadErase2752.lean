import HeavyHeadColumn2752
import Uniform2752InteriorBandMenu

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BandSites Columns
namespace Late
namespace View
variable (f : View) {n : ℕ}

def liftAge (i : Fin 3) : Fin 9 := ⟨3+i.val,by omega⟩

def tail (b : Site) (z : Arc) :=
  f.cell b (liftAge (Large.age z)) z.2.val

def ageBill (F : (Fin n → Fin 3) → ℚ) :=
  ∑ g : Fin n → Fin 3, (∏ i, Large.units (g i)) * F g

def eraseBill (d : Large.Menu) (F : Finset Arc → (Fin n → Fin 3) → ℚ) :=
  ∑ R ∈ (d.picks n).image restOf, ageBill (F R)

structure Maxima (d : Large.Menu) (P : Finset Arc → ℚ)
    (F : Finset Arc → (Fin n → Fin 3) → ℚ) : Prop where
  nn : ∀ R ∈ (d.picks n).image restOf, ∀ g, 0 ≤ F R g
  pay : ∀ p ∈ d.picks n, P p.1 ≤ F (restOf p) (Large.code p).1

theorem erase (b : Fin n → Site) (ok : ∀ i, f.Allowed (b i))
    (d : Large.Menu) (P : Finset Arc → ℚ) (F : Finset Arc → (Fin n → Fin 3) → ℚ)
    (maxima : Maxima d P F) :
    (∑ p ∈ d.picks n, (∏ i, f.tail (b i) (p.2 i)) * P p.1) ≤
      eraseBill d F * ∏ i, f.allowance (b i) := by
  have map : ∀ p ∈ d.picks n, restOf p ∈ (d.picks n).image restOf :=
    fun p hp => mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to map,eraseBill,sum_mul]
  refine sum_le_sum fun R hr => ?_
  let w := fun (i : Fin n) (j : Fin 3) (x : Fin 33) => f.cell (b i) (liftAge j) x.val
  refine completion_bound ((d.picks n).filter fun p => restOf p = R) ?_
    (F R) (maxima.nn R hr) (fun p => P p.1) ?_ w (fun i => f.allowance (b i))
    (fun _ _ _ => f.cell_nn _ _ _) ?_
  · intro p hp
    obtain ⟨mem,eq⟩ := mem_filter.mp hp
    rw [← eq]
    exact (d.valid mem).2
  · intro p hp
    obtain ⟨mem,eq⟩ := mem_filter.mp hp
    rw [← eq]
    exact maxima.pay p mem
  intro i j
  have h := f.column_cap (b i) (liftAge j) 33 (ok i) (by change 3 ≤ 3+j.val; omega)
  simpa only [w,liftAge,Large.units,show 3+j.val+1 = 4+j.val by omega] using h
end View

end Late
#print axioms Late.View.erase
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
