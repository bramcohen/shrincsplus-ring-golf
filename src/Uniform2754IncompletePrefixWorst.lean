import Uniform2754IncompletePrefixPlanBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem.Layout
local instance : DecidableEq Plan := Classical.decEq _

theorem worst (cost : ↥(catalog j k L q) → ℚ) (nn : ∀ d, 0 ≤ cost d)
    (D : Plan → Ledger q) (w b : Plan → ℚ) (pos : ∀ u, 0 ≤ w u)
    (row : ∀ d : ↥(catalog j k L q), probability (population d) ≤ w (plan d) * charge (D (plan d)) d)
    (cap : ∀ d, w (plan d) * cost d * (D (plan d)).moment (plan d).pattern.degree ≤ b (plan d)) :
    grouped cost ≤ ∑ u ∈ menu j k L q, b u := by
  have maps (d : ↥(catalog j k L q)) (m : d ∈ univ) : plan d ∈ menu j k L q :=
    mem_image_of_mem (fun d : ↥(catalog j k L q) => plan d) m
  rw [grouped,←sum_fiberwise_of_maps_to maps]
  refine sum_le_sum fun u hu => ?_
  let S := univ.filter fun d : ↥(catalog j k L q) => plan d = u
  have ne : S.Nonempty := by
    obtain ⟨d,hd,eq⟩ := mem_image.mp hu
    exact ⟨d,mem_filter.mpr ⟨hd,eq⟩⟩
  obtain ⟨a,ha,mx⟩ := exists_max_image S cost ne
  have same (d) (hd : d ∈ S) : plan d = u := (mem_filter.mp hd).2
  have lim := cap a
  rw [same a ha] at lim
  refine le_trans (planBill same (D u) cost (mul_nonneg (pos u) (nn a)) ?_) lim
  intro d hd
  have e := row d
  rw [same d hd] at e
  exact (mul_le_mul_of_nonneg_left (mx d hd) (probNN _)).trans
    ((mul_le_mul_of_nonneg_right e (nn a)).trans (le_of_eq (mul_right_comm ..)))

#print axioms worst
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
