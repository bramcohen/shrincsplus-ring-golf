import Uniform2754OrdinaryHistoryProbeRimComponents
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

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

theorem makeExit (w : Path) (lo : 36 ≤ t) (h : n < 45-t) :
    ∃ u ∈ exitAt w t,stamp u=t+1+n := by
  have p := tapeReach w.site w.dir w.follows 36 (t-36)
  rw [Nat.add_sub_of_le lo] at p
  have f : frontier w (t+1+n-36) (departure w t n) :=
    markFront (branchStep lo p) (by omega) (smallOffset _ _)
  let u : StampKey w := ⟨(⟨t+1+n-36,by omega⟩,departure w t n),mem_filter.mpr ⟨mem_univ _,f⟩⟩
  have k : stamp u=t+1+n := by simp only [stamp,u];omega
  refine ⟨u,leavesMark.mpr ⟨by omega,?_⟩,k⟩
  rw [k,Nat.add_sub_cancel_left]
  rfl

theorem stampEq (x y : StampKey w) (g : stamp x=stamp y) (h : pt x=pt y) : x=y :=
  Subtype.ext (Prod.ext (Fin.ext (Nat.add_left_cancel g)) h)

theorem sumExit (lo : 36 ≤ t) (g : StampKey w → ℚ) (d : ℕ) (k : d ≤ 45-t)
    (fee : ∀ u ∈ exitAt w t,g u = if stamp u-(t+1)<d then 1 else 0) :
    (∑ u ∈ exitAt w t,g u) = d := by
  rw [sum_congr rfl fee,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 1
  refine Eq.trans ?_ (card_range d)
  apply card_bij (fun u _ => stamp u-(t+1))
  · exact fun _ h => mem_range.mpr (mem_filter.mp h).2
  · intro x hx y hy e
    obtain ⟨a,b⟩ := leavesMark.mp (mem_filter.mp hx).1
    obtain ⟨c,f⟩ := leavesMark.mp (mem_filter.mp hy).1
    exact stampEq x y (by omega) (by rw [b,f,e])
  intro i hi
  rw [mem_range] at hi
  obtain ⟨u,hu,p⟩ := makeExit (n:=i) w lo (by omega)
  exact ⟨u,mem_filter.mpr ⟨hu,by omega⟩,by omega⟩
#print axioms sumExit
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
