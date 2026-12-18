import Uniform2754OrdinaryHistoryProbeTreeTrace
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
variable {w a : Path} {c : PhysicalRanks.Column} {r : Atom (entire w)}
    {J : Type} {j : J} {ranks : Ranks J}

theorem supplies (z : report (entire w) a c=some r) {t : ℕ} (lo : 36≤t) (hi : t<44)
    {s : Leaves} (h : s ∈ all (45-t)) (e : Boundary)
    (time : 36+r.1.val.1.val=t+1+layer e)
    (site : r.1.val.2=parentAt e (Sibling w t)) :
    (∃ ys ∈ paths s,serves w ranks (completePath a c) c j (.later t ys)) ↔
    e ∈ banned s := by
  have l : layer e < 45-t := by omega
  rw [banIff h e (t+1) (Sibling w t) l (by omega)]
  apply exists_congr
  intro ys
  refine and_congr_right fun hy => ?_
  have u := (memWords _ _).mp (selected h hy)
  rw [beforeOrAfter z lo hi u,time,site]
  simp [show ¬ t+1+layer e ≤ t by omega,show t<t+1+layer e by omega,eq_comm]

#print axioms supplies
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
