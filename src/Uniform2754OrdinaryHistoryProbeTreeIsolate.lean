import Uniform2754OrdinaryHistoryProbeTreeGuard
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

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

omit [Fintype J] in
theorem onlyHere (lo : 36 ≤ t) (hi : t < 44) (w : Path) (e : ↥(internal (45-t)))
    (a : Pattern (position w lo e).val) (j : J) {q : Probe}
    (h : q ∈ recorded w ranks S (some ⟨position w lo e,a⟩,j)) :
    ∃ ys,q=.later t ys := by
  obtain ⟨a',k,g⟩ := reportExist (position w lo e) a
  have u := (mem_filter.mp h).1
  rw [←g] at h
  have z := (exactRecord k u).mp h
  have time : 36+(position w lo e).val.1.val=t+1+layer e.val := by
    simp only [position];omega
  cases q with
  | early | cover => exact False.elim z
  | later s ys =>
    have eq := hitsOne g e.val time rfl lo z
    exact ⟨ys,by rw [eq]⟩
  | last i =>
    have g' := present g
    have front : frontier w (position w lo e).val.1.val
        ((completePath a' a.1).site (36+(position w lo e).val.1.val)) := by
      rw [g'.2]
      exact g'.1
    exact False.elim (noGuard e.val time g'.2 lo hi front (by omega)
      (g:=ranks.column a.1) (l:=ranks.last) (i:=i) z)

theorem isolate (w : Path) (lo : 36 ≤ t) (hi : t < 44)
    (U V : Finset Probe) (eq : ∀ ys,Probe.later t ys ∈ U ↔ Probe.later t ys ∈ V)
    (u : ↥(entire w)) (hu : u ∈ sitesOf w lo) :
    Center.occupancy v S w ranks U u = Center.occupancy v S w ranks V u := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp hu
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro j _
  have h (q : Probe) (hq : q ∈ recorded w ranks S (some ⟨position w lo e,a⟩,j)) :
      q ∈ U ↔ q ∈ V := by
    obtain ⟨ys,rfl⟩ := onlyHere ranks lo hi w e a j hq
    exact eq ys
  have k : (∀ q ∈ U,q ∉ recorded w ranks S (some ⟨position w lo e,a⟩,j)) ↔
      (∀ q ∈ V,q ∉ recorded w ranks S (some ⟨position w lo e,a⟩,j)) :=
    ⟨fun g q hq z => g q ((h q z).mpr hq) z,fun g q hq z => g q ((h q z).mp hq) z⟩
  simp only [k]
#print axioms isolate
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
