import Uniform2754OrdinaryHistoryProbeTreePositions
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

theorem used (tot : ∑ j,v j=1) (w : Path) (lo : 36≤t) (hi : t<44)
    {s : Leaves} (h : s ∈ all (45-t)) (keep : ∀ ys ∈ paths s,Probe.later t ys ∈ S) :
    (∑ u ∈ sitesOf w lo,Center.occupancy v S w ranks (family t (paths s)) u) = blocked s := by
  rw [sitesOf,sum_image (positionInj w lo).injOn]
  have k : (∑ e : ↥(internal (45-t)),if e.val ∈ banned s then (1:ℚ) else 0) =
      (blocked s:ℚ) := by
    let B := (univ : Finset ↥(internal (45-t))).filter (fun e => e.val ∈ banned s)
    have eq : B.image Subtype.val = banned s := by
      ext e
      constructor
      · rintro he
        obtain ⟨x,hx,rfl⟩ := mem_image.mp he
        exact (mem_filter.mp hx).2
      intro he
      exact mem_image.mpr ⟨⟨e,limited h he⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
    have c := congrArg Finset.card eq
    rw [card_image_of_injective _ Subtype.val_injective,banCount] at c
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact congrArg Nat.cast c
  refine Eq.trans ?_ k
  apply sum_congr rfl
  intro e _
  exact seamUse v ranks tot lo hi h e.val (by simp only [position];omega) rfl keep
#print axioms used
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
