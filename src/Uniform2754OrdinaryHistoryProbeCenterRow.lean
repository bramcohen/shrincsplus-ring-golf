import Uniform2754OrdinaryHistoryProbeCenterAgree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Center
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

structure Row {X : Type} (p : X → Path) (w : Path) where
  pool : Finset X
  M : ℚ
  center : ∀ x ∈ pool,(p x).site 36=w.site 36
  cap : Reentry.Sparse p blank pool 36 M

abbrev Word := Fin 8 → Bool
variable (r : Ranks J) (S : Finset Probe)
def bright (w : Path) (b : Word) (c : PhysicalRanks.Column) (j : J) :=
  S.filter fun q => ∃ a : Path,a.site 36=w.site 36 ∧ tailBits a 0=b ∧
    serves w r (completePath a c) c j q

theorem brightEq {c : PhysicalRanks.Column} {j : J} (e : a.site 36=w.site 36) :
    fired r S w a c j = bright r S w (tailBits a 0) c j := by
  ext q
  simp only [fired,bright,mem_filter]
  refine and_congr_right fun _ => ⟨fun h => ⟨a,e,rfl,h⟩,?_⟩
  rintro ⟨b,h,k,t⟩
  exact sameServes (h.trans e.symm) k t

theorem wordBound (a : Row p w) (b : Word) :
    ((a.pool.filter (fun x => tailBits (p x) 0=b)).card:ℚ) ≤ a.M / 256 := by
  rw [le_div_iff₀ (by norm_num)]
  have h := a.cap _ (filter_subset (fun x => tailBits (p x) 0=b) a.pool)
  rw [show (256:ℚ)=2^(44-36:ℕ) by norm_num]
  apply h
  intro x hx y hy
  refine ⟨rfl,?_⟩
  intro i li ui
  have e := congrFun ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      (⟨i-36,by omega⟩ : Fin 8)
  simpa only [tailBits,Nat.add_zero,Nat.add_sub_of_le li] using e

theorem applyBound (a : Row p w) (f : Word → ℚ) (low : ∀ i,0 ≤ f i) :
    (∑ x ∈ a.pool,f (tailBits (p x) 0)) ≤ ∑ b,a.M / 256 * f b := by
  rw [←sum_fiberwise_of_maps_to (show ∀ x ∈ a.pool,tailBits (p x) 0 ∈
    (univ : Finset Word) from fun _ _ => mem_univ _)]
  apply sum_le_sum
  intro b _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (wordBound a b) (low b))
  rw [←nsmul_eq_mul,←sum_const]
  exact le_of_eq (sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2)
#print axioms brightEq
#print axioms applyBound
end Center
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
