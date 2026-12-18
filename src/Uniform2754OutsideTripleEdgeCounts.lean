import Uniform2754HighSourceEnumeration
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Contacts Batch Finset Uniform2754.HighSource Cover
open scoped Classical
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

theorem templateCount (h m : ℕ) :
    (templates h m).card ≤ countAt 0 h (min h (m-1)) m (-1) 0 := by
  rw [←lengthBranches]
  refine (card_le_card ?_).trans (List.toFinset_card_le _)
  intro g hg
  exact List.mem_toFinset.mpr (includeRoutes (List.mem_toFinset.mp hg) (fun _ _ => Nat.zero_le _))

theorem seven : (templates 11 7).card ≤ 292 :=
  (templateCount 11 7).trans (by decide +kernel)

theorem eight : (templates 11 8).card ≤ 1002 :=
  (templateCount 11 8).trans (by decide +kernel)

#print axioms eight
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
