import Uniform2754OrdinaryHistoryProbeTreeRoute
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
