import Alias29PinFlexSelect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
variable {a : H → Path} {s J : ℕ} {d : Fin 4}
def exposed (a : Path) (w : Path) (s : ℕ) (d : Fin 4) :=
 ¬Models a w s .dark ∨ ∃ c : Fin 4,c.val<d.val ∧
   ∃ j ≤ 8,∃ x,x < size j ∧ markAt a w (s+c.val) j x
theorem clash {a : Path} {j : ℕ} {x : ℤ}
  (e : exposed a w s d) (m : markAt a w (s+d.val) j x) (b : x < size j)
  (l : j ≤ 8) : 9 ≤ d.val+j := by
 by_contra! bad
 rcases e with e|⟨c,h,k,t,y,u,v⟩
 · exact e (outside (i:=d.val) ⟨j,l,by omega,x,b,m⟩ d.isLt)
 rw [show s+d.val=s+c.val+1+(d.val-c.val-1) by omega] at m
 have := (laterOuter v t u m b).1
 omega
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
