import Uniform2754OrdinaryHistoryProbeTreeHit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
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
end

theorem reportExist {w : Path} (s : ↥(entire w)) (z : Pattern s.val) :
    ∃ a : Path,(completePath a z.1).site 36 ≠ w.site 36 ∧
      report (entire w) a z.1 = some ⟨s,z⟩ := by
  obtain ⟨a,hs,g⟩ := patternExist s.val z
  have sel : ∃ t : entire w,selectedSite a z.1 t.val := ⟨s,hs⟩
  have f : Seen w (completePath a z.1) sel.choose.val :=
    ⟨entireFront w _ sel.choose.property,(extSite a z.1 (by omega)).trans sel.choose_spec⟩
  have h : Seen w (completePath a z.1) s.val :=
    ⟨entireFront w _ s.property,(extSite a z.1 (by omega)).trans hs⟩
  have e : sel.choose=s := Subtype.ext (f.same h)
  have i : frontier w s.val.1.val ((completePath a z.1).site (36+s.val.1.val)) := by
    rw [h.2]
    exact h.1
  refine ⟨a,noCenter i (by omega),?_⟩
  rw [report,dif_pos sel,e,g]

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} {j : J} {ranks : Ranks J}
theorem touchedReport {t : ℕ} (lo : 36≤t) (hi : t<44)
    {s : Leaves} (h : s ∈ all (45-t)) (e : Boundary)
    {u : ↥(entire w)} (time : 36+u.val.1.val=t+1+layer e)
    (site : u.val.2=parentAt e (Sibling w t)) (z : Pattern u.val)
    {S : Finset Probe} (keep : ∀ ys ∈ paths s,Probe.later t ys ∈ S) :
    (∃ ys ∈ paths s,Probe.later t ys ∈ recorded w ranks S (some ⟨u,z⟩,j)) ↔
    e ∈ banned s := by
  obtain ⟨a,k,f⟩ := reportExist u z
  rw [←supplies (ranks:=ranks) (j:=j) f lo hi h e time site]
  apply exists_congr
  intro ys
  refine and_congr_right fun hy => ?_
  rw [←f]
  exact exactRecord k (keep ys hy)
#print axioms touchedReport
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
