import Uniform2754OrdinaryHistoryProbePoolPhysical
import Uniform2754OrdinaryHistoryProbeSignedOwner
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open Reentry.Partial Reentry.Partial.Flex Paired
variable {X H I : Type} {p : X → Path} {U : Finset X} {w : Path} {s : Status}
    {A : Bool → ℚ}

theorem futureKeeps (w : Path) (q : Vector11) (t : SampleIndex)
    (b : ℕ) (le : b ≤ 32) (a : Path) (u : Wide.Ticket) :
    u.keeps b a (target (futureTargets w q) t) ↔ u.keeps b a w := by
  have l : b+u.d.val < 36 := by omega
  have h : (target (futureTargets w q) t).dir (b+u.d.val)= w.dir (b+u.d.val) := by
    simp only [target,futureTargets,futurePath,if_pos l]
  have e : (target (futureTargets w q) t).site (b+u.d.val)= w.site (b+u.d.val) :=
    through36 w t.1 t.2.1 t.2.2.1.1 t.2.2.1.2.1 _ l.le
  simp only [Wide.Ticket.keeps,inGroup,Reentry.Partial.frame,Sibling,h,e]

theorem futureBox (w : Path) (q : Vector11) (t : SampleIndex)
    (Z : H → Finset X) (o : Wide.Bids H) (j : H) :
    Wide.pairBox p Z (target (futureTargets w q) t) o j = Wide.pairBox p Z w o j := by
  simp only [Wide.pairBox,futureKeeps w q t 28 (by decide),futureKeeps w q t 32 le_rfl]

def fromLive (h : Qualified p w U s A) (live : s.live=true) : Center.Row p w :=
  let e := (if_pos live).mp (show (if s.live then
    (∀ x ∈ U,(p x).site 36=w.site 36) ∧ Reentry.Sparse p blank U 36 (A false)
    else Law p w U A) from h)
  ⟨U,A false,e.1,e.2⟩

def fromAway (h : Qualified p w U s A) (away : s.live=false) (M : ℚ) (pad : A false ≤ M) :
    Account p w where
  pool := U
  A := A
  M := M
  law := by simpa only [Qualified,away,Bool.false_eq_true,if_false] using h
  mass := pad

#print axioms futureBox
#print axioms fromLive
#print axioms fromAway
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
