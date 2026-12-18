import Alias29PinFlexBill
import Alias29PinOuter
import Alias29PinLag
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

variable {i j : ℕ} {a : Path} {x : ℤ}
def lag (i : ℕ) := min 9 (44-(i+1))
theorem atTarget (f : FrameOf) (k : ℕ) (z : ℤ) :
    f.atSite k (target f k z) (1024+z) := by
  cases e : f.reverse <;> simp only [FrameOf.atSite,orient,target,e,Geometry.same,
    Bool.false_eq_true,↓reduceIte] <;> omega
theorem afterStamp (l : i < 36) (b : j ≤ 8) (m : markAt a w i j x)
    (sm : x < size j) {e : Pin} (hs : stamp w e) {c : Column}
    (hit : extendedSite a c e.1=e.2) : i+1+lag i ≤ min e.1 44 := by
  obtain ⟨d,k,bk,z,lz,uz,rfl⟩ := hs
  change i+1+lag i ≤ min (36+d.val+1+k) 44
  unfold lag
  by_cases h : 44 ≤ 36+d.val+1+k
  · omega
  change extendedSite a c (36+d.val+1+k) = target (frame w (36+d.val)) k z at hit
  rw [extendedSite,if_pos (by omega : 36+d.val+1+k≤44)] at hit
  have pos := size_pos k
  have v : markAt a w (i+1+(36+d.val-(i+1))) k z := by
    rw [Nat.add_sub_of_le (by omega : i+1 ≤ 36+d.val)]
    refine ⟨lz,by omega,?_⟩
    change (frame w (36+d.val)).atSite k (a.site (36+d.val+1+k)) (1024+z)
    rw [hit]; exact atTarget .. 
  have := (laterOuter m b sm v (by omega)).1
  omega
theorem afterRun (l : i < 36) (b : j ≤ 8) (m : markAt a w i j x)
    (sm : x < size j) {r : Run} (v : Models8 a w r) (t : r.toll=1) :
    i+1+lag i ≤ 36+r.first8 := by
  obtain ⟨_,lo,hi⟩ := Run.span8 v.1 (by rintro rfl;contradiction)
  have d := Run.arriving8 v.1 t
  rw [←v.2 _ (lo.trans_le hi)] at d
  have e := usedAlias _ _ ((arrivalEq a w (36+r.first8)).mp d)
  rw [show 36+r.first8=i+1+(36+r.first8-(i+1)) by omega] at e
  have := (returnAlias m b e).resolve_left (fun q => sm.ne q.2)
  unfold lag
  omega
#print axioms afterRun
#print axioms afterStamp

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
