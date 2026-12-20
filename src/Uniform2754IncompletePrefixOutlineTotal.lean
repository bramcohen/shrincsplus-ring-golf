import Uniform2754IncompletePrefixOutlineBill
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
local instance : DecidableEq Outline := Classical.decEq _

def outlines (j : Fin 44) (k : Fin 3) (L q : ℕ) :=
  univ.image (fun d : ↥(catalog j k L q) => outline (plan d))

def factor (o : Outline) := 2 * (1/2:ℚ)^o.pattern.bits

theorem outlineTotal (hn : 0 < q) (early : j.val < 34)
    (cost : ↥(catalog j k L q) → ℚ) (nn : ∀ d, 0 ≤ cost d)
    (b : Outline → ℚ) (cap : ∀ d, factor (outline (plan d)) *
      ((allRows j k hn).moment (plan d).pattern.degree * cost d) ≤ b (outline (plan d))) :
    grouped cost ≤ ∑ o ∈ outlines j k L q, b o := by
  have maps (d : ↥(catalog j k L q)) (m : d ∈ univ) :
      outline (plan d) ∈ outlines j k L q :=
    mem_image_of_mem (fun d : ↥(catalog j k L q) => outline (plan d)) m
  rw [grouped,←sum_fiberwise_of_maps_to maps]
  refine sum_le_sum fun o ho => ?_
  let S := univ.filter fun d : ↥(catalog j k L q) => outline (plan d) = o
  have ne : S.Nonempty := by
    obtain ⟨d,hd,eq⟩ := mem_image.mp ho
    exact ⟨d,mem_filter.mpr ⟨hd,eq⟩⟩
  obtain ⟨a,ha,mx⟩ := exists_max_image S cost ne
  have same (d) (hd : d ∈ S) : outline (plan d) = o := (mem_filter.mp hd).2
  refine (outlineBill hn early same cost (nn a) mx).trans ?_
  rw [←same a ha,mul_assoc,mul_comm (cost a)]
  exact cap a

#print axioms outlineTotal
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
