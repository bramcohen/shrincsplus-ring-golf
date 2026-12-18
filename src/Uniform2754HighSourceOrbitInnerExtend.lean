import Uniform2754HighSourceOrbitInnerFee
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
open Finset Contacts Cover PhysicalRanks Paired Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
variable {a w : Path} {s i h k : ℕ} {y : ℤ} {d : Fin 4}

def reserved (a w : Path) (s : ℕ) (d : Fin 4) :=
  exposed a w s d ∨ ∃ c : Fin 4,c.val<d.val ∧ markAt a w (s+c.val) 0 1

theorem nextReserved (m : markAt a w i 0 1)
    (v : markAt a w (i+1+h) k y) (b : y < Geometry.size k) :
    10 ≤ h+1+k := by
  obtain ⟨z,g,e,r⟩ := nestedCone v b
  have c := coexist (a:=a) (i:=i+1) m.2.2 r
  rcases laterMarker (by decide : 0 ≤ 8) m.1 m.2.1 g e c with u|u
  · omega
  have q := u.2
  omega

theorem reservedClash (old : reserved a w s d)
    (v : markAt a w (s+d.val) k y) (b : y < Geometry.size k) (l : k≤8) :
    9 ≤ d.val+k := by
  rcases old with e|⟨c,h,m⟩
  · exact clash e v b l
  rw [show s+d.val=s+c.val+1+(d.val-c.val-1) by omega] at v
  have := nextReserved m v b
  omega

theorem reservedSilent (m : markAt a w (s+d.val) 0 1)
    (quiet : (event a w (s+d.val+1)).arrival ≠ true) :
    ¬reserved a w s d := by
  rintro (h|⟨c,lt,p⟩)
  · exact zeroNotExposed m quiet h
  have r := zeroAlias m
  rw [show s+d.val+1=s+c.val+1+(d.val-c.val) by omega] at r
  rcases returnAlias p (by decide) r with t|t <;> omega
variable {I : Type} {p : I → Path}
theorem reservedCost {i : I} (small : d.val ≤ 2) (old : reserved (p i) w s d)
    (quiet : (event (p i) w (s+d.val+1)).arrival ≠ true) :
    inside p w s d i ≤ (if d.val=2 then 4 else 0) := by
  by_cases e : 0 < inside p w s d i
  · unfold inside at *
    obtain ⟨j,h,x,m,u,v⟩ := Wave.InnerQuota.point e
    change markAt (p i) w (s+d.val) j x at m
    rcases v with v|⟨rfl,rfl⟩
    · have := reservedClash old m v (by omega)
      have ej : j=7 := by omega
      subst j
      have b := Wave.InnerQuota.bound (i:=7) (x:=x) (by decide)
      rw [u,if_pos (show d.val=2 by omega)]
      omega
    exact (reservedSilent m quiet old).elim
  omega
#print axioms reservedCost
#print axioms reservedClash
#print axioms reservedSilent
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
