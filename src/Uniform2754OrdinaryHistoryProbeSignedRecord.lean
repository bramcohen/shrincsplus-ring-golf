import Uniform2754OrdinaryHistoryProbeSignedTransfer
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

variable {w a : Path} {c : PhysicalRanks.Column} {r : Atom (entire w)}
    {J : Type} {j : J} {ranks : Ranks J}
theorem exactRecord {S : Finset Probe} {q : Probe}
    (start : (completePath a c).site 36 ≠ w.site 36) (need : q ∈ S) :
    q ∈ recorded w ranks S (report (entire w) a c,j) ↔
      serves w ranks (completePath a c) c j q := by
  refine ⟨?_,records w ranks S start need⟩
  intro h
  obtain ⟨_,b,f,t,g,k⟩ := mem_filter.mp h
  change report (entire w) b f = report (entire w) a c at g
  obtain ⟨r,d,_⟩ := reportSeen t (possible w ranks k)
  exact serveTransfer d (g.symm.trans d) k

theorem beforeOrAfter (e : report (entire w) a c = some r)
    {t : ℕ} {ys : List Bool} (lo : 36≤t) (hi : t<44) (len : ys.length=45-t) :
    serves w ranks (completePath a c) c j (.later t ys) ↔
    (36+r.1.val.1.val ≤ t ∧ Direct (unitTape (completePath a c)) w
      (fun _ => ranks.helper j) ranks.goal t) ∨
      (t < 36+r.1.val.1.val ∧ r.1.val.2 = trace ys (t+1) (Sibling w t) (36+r.1.val.1.val)) := by
  have k := present e
  have fr : frontier w r.1.val.1.val ((completePath a c).site (36+r.1.val.1.val)) := by
    rw [k.2];exact k.1
  constructor
  · rintro ⟨_,_,_,p|p⟩
    · exact Or.inl ⟨directBefore fr (by omega) lo hi.le p,p⟩
    rcases serveHit (u:=ranks.helper j) (v:=ranks.goal) fr (by omega) lo hi len p with p|⟨u,h⟩
    · exact Or.inl ⟨directBefore fr (by omega) lo hi.le p,p⟩
    exact Or.inr ⟨u,k.2.symm.trans h⟩
  rintro (⟨_,p⟩|⟨u,h⟩)
  · exact ⟨lo,hi,len,Or.inl p⟩
  exact ⟨lo,hi,len,Or.inr (childOf ys u (by omega) (k.2.trans h))⟩
#print axioms exactRecord
#print axioms beforeOrAfter
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
