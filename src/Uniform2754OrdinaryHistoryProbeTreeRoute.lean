import Uniform2754OrdinaryHistoryProbeTreeHit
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

theorem previous (x : Site) (b : Bool) : ∃ y : Site,step y b=x := by
  have h : Function.Bijective (fun y => step y b) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => singleStep h,rfl⟩
  exact h.2 x

theorem routeExist (d : ℕ → Bool) (n : ℕ) (x : Site) :
    ∃ a : Path,a.dir=d ∧ a.site n=x := by
  induction n generalizing x with
  | zero =>
    let z := Nat.rec (motive:=fun _ => Site) x (fun i u => step u (d i))
    exact ⟨⟨z,d,fun _ => rfl⟩,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨y,f⟩ := previous x (d n)
    obtain ⟨a,e,g⟩ := ih y
    exact ⟨a,e,by rw [a.follows,e,g,f]⟩

theorem patternExist (s : Point) (z : Pattern s) :
    ∃ a : Path,selectedSite a z.1 s ∧ tailBits a s.1.val=z.2 := by
  rcases s with ⟨n,x⟩
  rcases z with ⟨c,b⟩
  let d : ℕ → Bool := fun t =>
    if h : t-(36+n.val)<8-n.val then b ⟨t-(36+n.val),h⟩ else false
  have h (a : Path) (e : a.dir=d) : tailBits a n.val=b := by
    funext i
    simp [tailBits,e,d,i.isLt]
  by_cases l : 36+n.val≤44
  · obtain ⟨a,g,k⟩ := routeExist d (36+n.val) x
    exact ⟨a,by simpa only [selectedSite,extendedSite,if_pos l] using k,h a g⟩
  obtain ⟨y,f⟩ := previous x c.1
  obtain ⟨a,g,k⟩ := routeExist d 44 y
  exact ⟨a,by simp only [selectedSite,extendedSite,if_neg l,k,f],h a g⟩

#print axioms patternExist
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
