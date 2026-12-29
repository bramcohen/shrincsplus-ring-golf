import Uniform2752InteriorBandLanePack
import Uniform2752InteriorBandRowKey

/-! Evaluate a row on the common list of labels or directly on
its own terms. Missing labels have zero coefficient. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Lanes
open Uniform2752InteriorBandTariff
open Uniform2752InteriorBandPrice (prodAt)
open Finset
set_option autoImplicit false

def evaluate (x : List ℕ) (r : Row) :=
  (r.map fun p => p.2 * prodAt x p.1).sum

theorem eq_value (x : List ℕ) (r : Row) (ks : List Label)
    (nd : Clean r) (uniq : ks.Nodup) (all : ∀ k ∈ r.map Prod.fst, k ∈ ks) :
    value ks x r = evaluate x r := by
  let f := fun k => rget r k * prodAt x k
  have sub : (r.map Prod.fst).toFinset ⊆ ks.toFinset := fun k hk =>
    List.mem_toFinset.mpr (all k (List.mem_toFinset.mp hk))
  have e : (∑ k ∈ (r.map Prod.fst).toFinset, f k) = ∑ k ∈ ks.toFinset, f k := by
    refine sum_subset sub fun k _ miss => ?_
    rw [List.mem_toFinset] at miss
    simp only [f,absent miss,zero_mul]
  rw [List.sum_toFinset f nd,List.sum_toFinset f uniq,List.map_map] at e
  refine e.symm.trans ?_
  unfold evaluate
  congr 1
  exact List.map_congr_left fun p hp => congrArg (fun n => n * prodAt x p.1) (lookup nd hp)

theorem row_value (x : List ℕ) (rows : List Row) {r : Row} (hr : r ∈ rows) (nd : Clean r) :
    value (labels rows) x r = evaluate x r :=
  eq_value x r _ nd (nodup rows) (fun _ h => member rows hr h)

#print axioms row_value
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Lanes
