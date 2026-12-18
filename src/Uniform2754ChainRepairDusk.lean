import Uniform2754ChainRepairSlots
import Uniform2754ChainRepairPulse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins
variable {z : Site} {a' w' : Contacts.Path}
open PhysicalRanks

theorem replica (h : Reentry.event a' w' 44=Reentry.event a w 44)
    (x y : GuardWord) : GuardR (endAt a' x) (endAt w' y) ↔ GuardR (endAt a x) (endAt w y) := by
  have z : sends a' w' 44 y.a x.a ↔ sends a w 44 y.a x.a := by rw [sends,h,sends]
  rw [sends_eq,sends_eq,a'.follows,a.follows] at z
  exact z

theorem endMatch (l : B≤44) (p : copies a a' z B 45)
    (h : copies w w' z B 44) (g : copies w w' z B 45)
    (e : Reentry.event a' w' 44=Reentry.event a w 44)
    (x y : GuardWord) (i : Fin 4) :
    Masks.supplies (endAt a' x) (endAt w' y) i ↔ Masks.supplies (endAt a x) (endAt w y) i := by
  have m (a : Contacts.Path) (x : GuardWord) : (endAt a x).mid=a.site 45 := (a.follows 44).symm
  have o (w : Contacts.Path) (y : GuardWord) : (endAt w y).opp=Sibling w 44 := rfl
  have b45 : B≤45 := by omega
  rw [Masks.supplies,Masks.supplies]
  split
  · simp only [GuardS,End.leaf,End.sib,m];simp only [endAt,p.1,p.2,g.1,g.2,←normalStep z b45,normalEq]
  split
  · simp only [GuardT,End.leaf,End.sib,m];simp only [endAt,p.1,p.2,g.1,g.2,←normalStep z b45,normalEq]
  rw [replica e,GuardX,GuardX,m,m,o,o,h.sibling l,p.1,←normalStep z b45,normalPair z b45]
#print axioms endMatch
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

