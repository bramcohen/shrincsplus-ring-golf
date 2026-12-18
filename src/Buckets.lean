import Mixed
namespace Short2755.Primary.Grid.Join.CoverageSplit.Joint
open ShrincsGolfCandidate.CodeW Shared RepairPool Finset Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
variable {U : ℕ}

abbrev Key (U : ℕ) := Fin U × Fin (2^roundL 0) × Fin (2^roundL 1)
def keys (U : ℕ) : Finset (Key U) := univ.image (@headKey U)
def mass (v : Pth U → ℚ) (k : Key U) :=
   ∑ q ∈ univ.filter (fun q => headKey q = k), v q
def localSaving (v : Pth U → ℚ) := ∑ k ∈ keys U, relief (mass v k)
def paired (v : Pth U → ℚ) := pairs (keys U) (mass v) / 2

theorem buckets (v : Pth U → ℚ) (hv : ∀ p, 0 ≤ v p) :
    topCost v - relief (∑ p, v p) ≤ paired v - localSaving v := by
  have h := charge (keys U) (mass v) (fun _ => sum_nonneg fun i _ => hv i)
  have ht : ∑ k ∈ keys U, mass v k = ∑ p, v p :=
    sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem headKey hi) v
  rw [ht,sum_sub_distrib] at h
  rw [topIdentity]
  change (∑ p, v p)^2 - relief (∑ p, v p) - (grouped v - localSaving v) ≤ paired v at h
  linarith only [h]

def jointBill (l : Labelled) :=
  l.entry.weight * ((paired (oldLight l) - localSaving (oldLight l)) / (4*d .equal))

theorem jointRow (l : Labelled) : detailed l ≤ jointBill l + restored l := by
  have hd := (repricing .equal).1
  have hv (p) : 0 ≤ oldLight l p :=
    le_min (l.paths p).direct.pos (by positivity)
  have he : RepairPool.light (old l.entry.paths) = ∑ p, oldLight l p := by
    rw [l.indexed,old,List.map_map]
    exact (sparse _ (fun k => (l.paths k).direct) l.unique (fun k hk => (l.zero k hk).1)).total
  have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (buckets _ hv)
    (show 0 ≤ 4*d .equal by positivity)) l.entry.pos
  rw [sub_div,mul_sub] at h
  rw [bill,restored,he]
  unfold jointBill topBill
  linarith only [h]

theorem jointRows (a : Plan) :
    a.rows ≤ a.sumBill jointBill + a.sumBill restored := by
  simp only [Plan.rows,Plan.sumBill,Finset.sum_map_toList,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun H _ => jointRow (a.label i H)
#print axioms jointRows
end
end Short2755.Primary.Grid.Join.CoverageSplit.Joint
