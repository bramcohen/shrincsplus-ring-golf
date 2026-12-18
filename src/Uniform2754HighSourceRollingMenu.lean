import Uniform2754OrdinaryHistoryProbeTreeFull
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
local instance eqProbeRollingMenu : DecidableEq Probe := Classical.typeDecidableEq Probe
def twoBits (w : Path) (t : ℕ) (p : Bool × Bool) :=
  [p.1,p.2] ++ if t=43 then [] else w.dir t :: List.replicate (42-t) (!w.dir t)

def twoWords (w : Path) (t : ℕ) := univ.image (twoBits w t)
def twoMenu (w : Path) :=
  guardSet ∪ slots.toFinset.biUnion (fun t => (twoWords w t).image (Probe.later t))

theorem twoSub (w : Path) (t : ℕ) (ht : t ∈ slots) : twoWords w t ⊆ words (45-t) := by
  intro y hy
  obtain ⟨p,_,rfl⟩ := mem_image.mp hy
  have b := (inSlots t).mp ht
  rw [memWords]
  unfold twoBits
  split <;> simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate] <;> omega

theorem twoNeed (w : Path) : ∀ q ∈ twoMenu w,required q := by
  intro q h
  rcases mem_union.mp h with a|a
  · obtain ⟨i,_,rfl⟩ := mem_image.mp a;trivial
  obtain ⟨t,ht,u⟩ := mem_biUnion.mp a
  obtain ⟨ys,m,rfl⟩ := mem_image.mp u
  have e := List.mem_toFinset.mp ht
  have d := (inSlots t).mp e
  exact ⟨d.1,d.2,(memWords _ _).mp (twoSub w t e m)⟩

theorem twoShort (w : Path) : (twoMenu w).card ≤ 37 := by
  have h : slots.toFinset.card ≤ 8 :=
    by decide
  apply le_trans (card_union_le _ _)
  apply le_trans (Nat.add_le_add card_image_le card_biUnion_le)
  apply le_trans (Nat.add_le_add_left (sum_le_sum (g:=fun _ => 4) (fun i _ => ?_)) _)
  · simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin];omega
  · apply le_trans card_image_le
    apply le_trans card_image_le
    simp
#print axioms twoShort
#print axioms twoNeed
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
