import Uniform2754OrdinaryHistoryProbeSignedEntire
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

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

def pick (R S : Finset Point) := univ.filter fun x : R => x.val ∈ S
theorem pickBound (R S : Finset Point) : (pick R S).card ≤ S.card := by
  have sub : (pick R S).image Subtype.val ⊆ S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2
  have h := card_le_card sub
  rw [card_image_of_injective _ Subtype.val_injective] at h
  exact h

def Fits (w : Path) (hit : Report (entire w) → Finset Probe) :=
  ∀ x,∀ q ∈ hit x,∃ a c, (completePath a c).site 36 ≠ w.site 36 ∧
    report (entire w) a c=x ∧ Possible w (completePath a c) q

variable {w : Path} {hit : Report (entire w) → Finset Probe}
def scope (e : Fits w hit) : Reach (entire w) hit where
  common := pick (entire w) (common w)
  extra := fun q => pick (entire w) (extra w q)
  fixed := (pickBound _ _).trans (commonBound w)
  localBound q := (pickBound _ _).trans (extraBound w q)
  dark := by
    apply eq_empty_of_forall_notMem
    intro q h
    obtain ⟨a,c,start,p,v⟩ := e _ q h
    obtain ⟨r,g,_⟩ := reportSeen start v
    rw [g] at p
    contradiction
  support := by
    intro r q h
    obtain ⟨a,c,start,p,v⟩ := e _ q h
    obtain ⟨r',g,t⟩ := reportSeen start v
    have := Option.some.inj (g.symm.trans p)
    subst r'
    rcases t with t|t
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,t⟩)
    exact Or.inr (mem_filter.mpr ⟨mem_univ _,t⟩)

theorem signedOK (e : Fits w hit) {n : ℕ} {b M : ℚ} (low : 0 ≤ b)
    (reserve : (32+6*n)*b ≤ M) :
    Signed.Good hit none n (table (entire w) 1033 M b) :=
  (scope e).good (by norm_num) (by exact_mod_cast entireBound w) low reserve

#print axioms signedOK
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
