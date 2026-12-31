import Alias29PinWideTicket
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
variable {a : H → Path} {s q z J : ℕ} {d : Fin 4}
def depth (s : ℕ) (d : Fin 4) (n : ℕ) :=
 if s+d.val+1 ≤ 34 then 8 else
 min 7 (8-d.val + (if n ≤ 10 then 1 else 0) + (if n ≤ 5 then 1 else 0))
def demand (q z s : ℕ) (d : Fin 4) (J : ℕ) :=
 if s+d.val+1 ≤ 34 then Wave.longGoal q z (s+d.val+1) J
 else Wave.threshold q z (s+d.val+1) J
def invoice (q z s : ℕ) (d : Fin 4) (n : ℕ) :=
 let J := depth s d n
 demand q z s d J - n*(2^(d.val+1)-2^(9-J))
def Ticket.credit (t : Ticket) (J : ℕ) := t.n+2-2^(9-J)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
