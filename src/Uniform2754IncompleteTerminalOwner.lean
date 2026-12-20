import Uniform2754IncompleteTerminalSelect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
open Partial PhysicalRanks
variable {j : ℕ} {xs : List (Mark (Fin n))}

theorem keyUnique (lo : 36 ≤ j) (h : repair k r b j xs) :
    Function.Injective (fun i : Fin xs.length => (xs.get i).key) := by
  intro i l eq
  obtain ⟨d,u,_⟩ := halfSmall h (List.get_mem xs i)
  obtain ⟨e,v,_⟩ := halfSmall h (List.get_mem xs l)
  dsimp only at eq
  rw [eq] at u
  have a : (xs.get i).i = (xs.get l).i := by
    rcases lt_trichotomy (xs.get i).i (xs.get l).i with less|same|more
    · exact False.elim (FrameOf.noLater u v less (by omega))
    · exact same
    exact False.elim (FrameOf.noLater v u more (by omega))
  rw [a] at u
  have x := sameTime u v (by omega)
  apply Band.inject h
  simp only [Band.clip,Cover.profile,a,x]

theorem outsideRepair (lo : 36 ≤ j) (hi : j < 44) (h : repair k r b j xs)
    {m : Mark (Fin n)} (hm : m ∈ xs) :
    outerAt (Event.path k (b m.key)) (Event.path k r) 36 (j-36) := by
  obtain ⟨d,u,x⟩ := halfSmall h hm
  refine ⟨m.i,by omega,by omega,m.x,by have := size_pos m.i;omega,?_⟩
  rw [Nat.add_sub_of_le lo]
  exact u

def col (a : Ticket) : PhysicalRanks.Column :=
  (Event.turn a 44,Event.turn a 45,rankEquiv.symm (Paths.splitRanks a.2).2)

theorem sameSite (k : Fin 3) (x : Ticket) {l : ℕ} (le : l ≤ 45) :
    (completePath (Event.path k x) (col x)).site l = (Event.path k x).site l := by
  by_cases h : l ≤ 44
  · exact unchangedSite _ _ h
  rw [show l = 45 by omega,nextColumn]
  exact ((Event.path k x).follows 44).symm

theorem noGuard (lo : 36 ≤ j) (hi : j < 44) (h : repair k r b j xs)
    {m : Mark (Fin n)} (hm : m ∈ xs) :
    ¬ Affects (Event.terminal k (b m.key)) (Event.terminal k r) := by
  apply allFree (a:=Event.path k (b m.key)) (w:=Event.path k r)
    (c:=col (b m.key)) (b:=col r) (i:=j-36) _ (by omega)
  obtain ⟨d,u,x⟩ := halfSmall h hm
  refine ⟨m.i,by omega,by omega,m.x,by have := size_pos m.i;omega,?_⟩
  rw [Nat.add_sub_of_le lo,markAt,extFrame _ _ hi]
  refine ⟨u.1,u.2.1,?_⟩
  change (Partial.frame _ j).atSite m.i
    ((completePath (Event.path k (b m.key)) (col (b m.key))).site (j+1+m.i)) _
  rw [sameSite _ _ (by omega)]
  exact u.2.2

#print axioms keyUnique
#print axioms noGuard
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
