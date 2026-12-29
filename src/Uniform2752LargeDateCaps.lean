import Uniform2752LargePortTotals

/-!
# Last eight date prices by width and load

Regenerate from the repository root with
`python3 -IB generators/large_date_caps.py`.
Each date has three lists in width order, with loads 29 through 45.
Each cell sums the nine integer ceilings from deep_final.py.
Only the sums are used to compare with physical histories.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Finset
open scoped Classical
noncomputable section

private def dates : List (List ℕ) := [
  [12530739, 6624494, 3354382, 1629678, 760893, 341935, 148115, 61932, 25031, 9794, 3716, 1371, 494, 177, 65, 27, 14],
  [6163432, 3587233, 1999739, 1069486, 549577, 271743, 129462, 59503, 26419, 11344, 4718, 1904, 748, 288, 110, 44, 21],
  [58317, 34288, 19313, 10438, 5423, 2713, 1310, 613, 279, 124, 57, 28, 16, 11, 10, 9, 9],
  [6639055, 3522260, 1790216, 873191, 409398, 184797, 80429, 33802, 13739, 5410, 2068, 770, 282, 103, 41, 19, 12],
  [3250551, 1898061, 1061693, 569813, 293882, 145862, 69763, 32195, 14354, 6192, 2589, 1051, 417, 164, 65, 29, 15],
  [30692, 18105, 10233, 5551, 2896, 1456, 708, 335, 154, 71, 35, 19, 13, 10, 9, 9, 9],
  [3510653, 1866328, 950837, 465055, 218731, 99087, 43302, 18282, 7469, 2958, 1140, 430, 162, 62, 28, 16, 13],
  [1720565, 1006159, 563748, 303138, 156677, 77949, 37382, 17304, 7742, 3354, 1410, 578, 232, 95, 41, 21, 14],
  [16262, 9607, 5439, 2956, 1547, 781, 382, 183, 87, 43, 23, 15, 12, 10, 10, 10, 11],
  [2702502, 1441238, 736675, 361544, 170661, 77609, 34060, 14451, 5935, 2371, 928, 364, 151, 74, 76, 71, 73],
  [1320753, 774597, 435289, 234772, 121717, 60750, 29235, 13581, 6105, 2665, 1138, 488, 203, 98, 62, 51, 52],
  [12472, 7391, 4198, 2293, 1205, 616, 305, 153, 82, 53, 32, 29, 32, 37, 46, 54, 62],
  [5113349, 2717075, 1383165, 675769, 317403, 143553, 62615, 26380, 10752, 4246, 1629, 609, 225, 84, 33, 16, 11],
  [2507664, 1465760, 820607, 440770, 227495, 112994, 54083, 24980, 11150, 4816, 2016, 821, 328, 130, 53, 25, 14],
  [23708, 13997, 7916, 4298, 2244, 1130, 549, 261, 121, 57, 29, 16, 12, 10, 9, 9, 9],
  [2651477, 1413652, 722248, 354248, 167095, 75923, 33285, 14102, 5784, 2301, 891, 337, 126, 49, 21, 11, 8],
  [1295361, 759411, 426491, 229835, 119033, 59337, 28509, 13221, 5926, 2572, 1083, 444, 179, 72, 31, 15, 10],
  [12226, 7240, 4109, 2239, 1174, 593, 291, 139, 66, 32, 17, 11, 8, 7, 7, 7, 7],
  [1809828, 968090, 496380, 244412, 115770, 52836, 23272, 9907, 4082, 1631, 632, 240, 89, 34, 15, 8, 6],
  [883302, 519190, 292399, 158050, 82124, 41082, 19814, 9228, 4154, 1811, 765, 316, 126, 50, 21, 10, 6],
  [8335, 4946, 2813, 1536, 806, 408, 200, 95, 45, 21, 10, 6, 4, 4, 4, 4, 4],
  [1392024, 746115, 383398, 189228, 89863, 41132, 18177, 7770, 3215, 1294, 510, 201, 83, 41, 44, 42, 43],
  [677450, 398857, 225016, 121845, 63431, 31796, 15371, 7175, 3242, 1422, 611, 264, 110, 53, 33, 28, 29],
  [6385, 3796, 2163, 1184, 623, 319, 157, 78, 41, 27, 15, 14, 16, 20, 25, 30, 35]]

def dateCap (k : Fin 3) (q j : ℕ) : ℕ :=
  if q < 29 ∨ j < 36 then 0 else
    ((dates.getD ((j-36)*3+k.val) []).getD (q-29) 0)

private def allLoads (j : ℕ) : ℕ :=
  ∑ k : Fin 3, ∑ i ∈ Ico 28 45, dateCap k (i+1) j

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
private theorem perDate : ∀ i : Fin 8, allLoads (i.val+36) = dateTicks (i.val+36) := by
  decide +kernel

theorem dateBounds (p : Prices)
    (h : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      ∀ j ∈ Ico 36 44, last p k (i+1) j ≤ dateCap k (i+1) j) :
    ∀ j ∈ Ico 36 44, below (fun k q => last p k q j) ≤ dateTicks j := by
  intro j hj
  have e : allLoads j = dateTicks j := by
    obtain ⟨lo, hi⟩ := mem_Ico.mp hj
    simpa only [Nat.sub_add_cancel lo] using perDate ⟨j-36, by omega⟩
  rw [← e]
  rw [below_eq]
  unfold allLoads
  rw [Nat.cast_sum]
  refine sum_le_sum fun k _ => ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun i hi => ?_
  have := mem_Ico.mp hi
  have cut : ∀ t : Fin 3, 46 ≤ edgeCut t := by decide +kernel
  have hk := cut k
  exact h k i (mem_range.mpr (by omega)) ⟨by omega, by omega⟩ (by omega) j hj

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
