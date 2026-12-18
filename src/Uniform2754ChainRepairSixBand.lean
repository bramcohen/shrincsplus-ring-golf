import Uniform2754ChainRepairSixEnvelope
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

namespace Fees
open Wide.Repair
attribute [local irreducible] lines

def token (d : Fin 4) (r : Fin 7) (b : Bool) : Wide.Ticket :=
  ⟨d,if b then r.val+2 else r.val+1,Wide.Repair.width (r.val+1),by split <;> omega⟩

def fringe (d : Fin 4) : Wide.Ticket :=
  ⟨d,0,Wide.Repair.width 0,by decide⟩

theorem edgeFacts :
    (options 8 0 (Wide.Repair.width 0)).card=1 ∧
    (0:ℤ)∈options 8 0 (Wide.Repair.width 0) ∧
    ∀ r : Fin 7,
      (0:ℤ)∈options 8 (r.val+1) (Wide.Repair.width (r.val+1)) ∧
      (0:ℤ)∉options 8 (r.val+2) (Wide.Repair.width (r.val+1)) := by decide +kernel

theorem divideTicket {t : Wide.Ticket} {d : Fin 4} (h : Wide.Repair.legal s d t) :
    (t=fringe d ∧ t.j=0) ∨
    ∃ r : Fin 7,r.val+1<Wide.Repair.cut s d ∧ ∃ b,t=token d r b := by
  have g := legalBand h
  have l : Wide.Repair.cut s d≤8 := by unfold Wide.Repair.cut;split <;> omega
  rcases t with ⟨e,j,m,u⟩
  have hd : e=d := h.1
  subst e
  let a := Wide.Repair.band j m
  have v : j=a ∨ 0<a ∧ j=a+1 := g.1
  have w : m=Wide.Repair.width a := g.2.1
  have z : a<Wide.Repair.cut s d := g.2.2.2
  by_cases y : a=0
  · have o : j=0 := by omega
    left
    simp [fringe,w,y,o]
  right
  let r : Fin 7 := ⟨a-1,by omega⟩
  have eq : r.val+1=a := Nat.sub_add_cancel (by omega)
  refine ⟨r,by omega,?_⟩
  rcases v with j0|j1
  · exact ⟨false,by simp [token,j0,eq,w]⟩
  · exact ⟨true,by simp [token,j1.2,eq,w,show r.val+2=a+1 by omega]⟩

theorem tokenSize (d : Fin 4) (r : Fin 7) (b : Bool) (J : ℕ) :
    (token d r b).credit J=2^(9-(r.val+1))-2^(9-J) := by
  simp only [token,Wide.Ticket.credit,Wide.Repair.width]
  rw [Nat.sub_add_cancel (show 2 ≤ 2^(9-(r.val+1)) from
    Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤9-(r.val+1)))]
#print axioms divideTicket
end Fees

end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

