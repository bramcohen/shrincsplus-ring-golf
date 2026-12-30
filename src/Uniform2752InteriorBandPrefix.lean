import Uniform2752InteriorBandForward

/-! Appending one donor preserves both table prefixes. See InteriorSlotState2752.md. -/
namespace Uniform2752InteriorBandRates
open Cache
set_option autoImplicit false

def prefixTables (I : Inputs) (v : Donors) (n : Nat) : Tables :=
  ((List.range n).map (fun i => triple I v (10+i)), (List.range n).map (six I v))

theorem padded_eq (I : Inputs) (A : Forward) (t : Nat)
    (h : A.tables = prefixTables I A.state.sel (min t 36)) :
    padded I A t = bandTables I A.state.sel := by
  unfold padded
  rw [h]
  unfold prefixTables bandTables
  simp only [← List.take_range, List.map_take,List.take_append_drop]

private theorem oldDonor (v : Donors) (x : List Nat) (i : Nat) (h : i < v.length) :
    (v ++ [x]).getD i zero10 = v.getD i zero10 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h]

private theorem oldTriple (I : Inputs) (v : Donors) (x : List Nat) (i : Nat) (h : i < v.length) :
    triple I (v ++ [x]) (10+i) = triple I v (10+i) := by
  have src (j : Nat) : source (v ++ [x]) (10+i) (10+j) = source v (10+i) (10+j) := by
    unfold source
    rw [oldDonor _ _ _ (by omega)]
  simp only [triple,four,src]

theorem pushTables_eq (I : Inputs) (v : Donors) (x : List Nat) (t : Nat) (h : v.length = t) :
    pushTables I (prefixTables I v t) (v ++ [x]) t = prefixTables I (v ++ [x]) (t+1) := by
  have eq₁ : ((List.range t).map fun i => triple I (v ++ [x]) (10+i)) =
      ((List.range t).map fun i => triple I v (10+i)) := by
    apply List.map_congr_left
    intro i hi
    exact oldTriple _ _ _ _ (h.symm ▸ List.mem_range.mp hi)
  have eq₂ : (List.range t).map (six I (v ++ [x])) = (List.range t).map (six I v) := by
    apply List.map_congr_left
    intro i hi
    unfold six
    rw [oldDonor v x i (h.symm ▸ List.mem_range.mp hi)]
  simp only [pushTables,prefixTables,List.range_succ,List.map_append,eq₁,eq₂,
    List.map_cons,List.map_nil]

#print axioms padded_eq
#print axioms pushTables_eq
end Uniform2752InteriorBandRates
