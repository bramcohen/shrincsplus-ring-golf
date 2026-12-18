import Alias29ColumnAdaptive
import Alias29ColumnSaltTree
import Alias29ColumnSaltAddress
namespace Alias29.Shortage.Replay.Salted
open ShrincsGolf Alias29.Images
open Short2755.Primary.RootGame.Alias29.External.Projection
open Short2755.Primary.RootGame.Alias29.External
open Alias29.Images.FieldTree.Sr Final Alias29.Contest
open scoped Classical
noncomputable section
set_option maxHeartbeats 430000
set_option maxRecDepth 5800
set_option exponentiation.threshold 10000
attribute [local irreducible] siteBook book msg

def saltFrame (q : Query) : Option Unit := if qLow q = 2 then some () else none
theorem plain {q : Query} (h : qLow q ≠ 2) : saltFrame q = none := if_neg h
theorem plainSite {x : Site} (ok : x.ok) : saltFrame x.query = none := by
  apply plain
  rw [Site.query,qLow_one,Site.words,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Site.tag_fields ok).1,
    (Site.tag_fields ok).2.2]
  decide
theorem plainMerge (p : BitVec 128 × BitVec 128) : saltFrame (Pk.merge p) = none := by
  apply plain
  rw [Pk.merge,qLow_one]
  change (0x80003200 : BitVec 64).toNat % 65536 ≠ 2
  decide
theorem plainRepeat (a : Ans) (j : Nat) (ok : j ≤ 1) : saltFrame (Pk.repeatQ j a) = none := by
  apply plain
  rw [Pk.repeatQ,qLow_one]
  change (Pk.header j).toNat % 65536 ≠ 2
  interval_cases j <;> decide
theorem outBook {q : Query} (e : q ∈ siteBook) : saltFrame q = none := by
  obtain ⟨x,ok,rfl⟩ := book_of_mem e
  exact plainSite ok
#print axioms plainRepeat
end
end Alias29.Shortage.Replay.Salted
