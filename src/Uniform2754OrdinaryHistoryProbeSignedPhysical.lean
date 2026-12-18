import Uniform2754OrdinaryHistoryProbeSignedActual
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
variable {J X : Type} [Fintype J] [DecidableEq J] {w : Path} {p : X → Path}
    (j0 : J) (v : J → ℚ) (r : Ranks J) (S : Finset Probe)

def fired (w : Path) (a : Path) (c : PhysicalRanks.Column) (j : J) :=
  S.filter fun q => serves w r (completePath a c) c j q

theorem firedEq {a : Path} {c : PhysicalRanks.Column} (j : J)
    (miss : a.site 36 ≠ w.site 36) :
    fired r S w a c j = recorded w r S (report (entire w) a c,j) := by
  have start : (completePath a c).site 36 ≠ w.site 36 := by
    rw [unchangedSite _ _ (by decide : 36≤44)];exact miss
  ext q
  by_cases need : q ∈ S
  · rw [exactRecord start need]
    simp [fired,need]
  simp [fired,recorded,need]

def realPrice : List (Account p w) → Finset Probe → ℚ
  | [],U => if U=∅ then 1 else 0
  | a::L,U =>
    ∑ z ∈ a.pool ×ˢ (univ : Finset PhysicalRanks.Column),
      (∑ j,v j * realPrice L (U \ fired r S w (p z.1) z.2 j))/1020

theorem actualEval (tot : ∑ j,v j=1) (L : List (Account p w)) (U : Finset Probe) :
    realPrice v r S L U = Signed.eval (recorded w r S) (L.map (Account.source j0 v)) U := by
  induction L generalizing U with
  | nil => rfl
  | cons a L ih =>
    let g := fun x => Signed.eval (recorded w r S) (L.map (Account.source j0 v))
      (U \ recorded w r S x)
    have dark (j : J) : g (none,j)=g (none,j0) := by
      have f (i : J) : recorded w r S (none,i) = ∅ :=
        subset_empty.mp ((recordsIn w r S none i).trans (scope (recordsFit w S)).dark.le)
      simp [g,f]
    rw [realPrice,List.map_cons,Signed.eval,sourceEval j0 v tot g dark a]
    apply sum_congr rfl
    intro z hz
    have miss : (p z.1).site 36 ≠ w.site 36 :=
      fun e => Bool.noConfusion ((a.law.base.start _ (mem_product.mp hz).1).mp e)
    simp only [g,firedEq r S _ miss,ih]
#print axioms actualEval
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
