import Uniform2754OrdinaryHistoryProbeTreeOne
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
variable {w a : Path} {s t n m : ℕ} {x y : Site}

variable {J : Type} {ranks : Ranks J} {j : J} {c : PhysicalRanks.Column}
    {r : Atom (entire w)} {ys : List Bool}
theorem hitsOne (g : report (entire w) a c=some r)
    (e : Boundary) (time : 36+r.1.val.1.val=t+1+layer e)
    (site : r.1.val.2=parentAt e (Sibling w t)) (lo : 36 ≤ t)
    (h : serves w ranks (completePath a c) c j (.later s ys)) : t=s := by
  have pos := (present g).2
  have k := pos.trans site
  obtain ⟨low,hi,len,_⟩ := show serves w ranks (completePath a c) c j (.later s ys) from h
  have q := (beforeOrAfter (ranks:=ranks) (j:=j) g low hi len).mp h
  rcases q with ⟨l,d⟩|⟨l,d⟩
  · have p : Pair ((completePath a c).site s) (Sibling w s) := by
      rcases d with ⟨_,m⟩|⟨_,m,_⟩
      · change (completePath a c).site (s+1) = Sibling w s at m
        rw [Path.follows] at m
        exact m ▸ pairStep _ _
      change step ((completePath a c).site s) (!((completePath a c).dir s))=Sibling w s at m
      exact m ▸ pairStep _ _
    exact oneSide lo low (by omega) (bornPair e time k l p)
      ⟨le_rfl,by rw [Nat.sub_self];exact here _⟩
  exact oneSlot e time k lo low (by omega) l ys len (pos.trans d)
#print axioms hitsOne
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
