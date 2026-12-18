import Uniform2754HighSourceOrbitInnerZero
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
open Finset Contacts Cover PhysicalRanks Paired Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
variable {I : Type} {a : I → Path} {w : Path} {s : ℕ} {d : Fin 4}

def inside (a : I → Path) (w : Path) (s : ℕ) (d : Fin 4) :=
  Wave.InnerQuota.credit (frame w (s+d.val)) (paths a) (s+d.val+1)

theorem firstFree {i : I} (m : markAt (a i) w (s+d.val) 0 0) :
    inside a w s d i = 0 := by
  have r : (frame w (s+d.val)).marker (paths a) (s+d.val+1) 0 0 i := m
  rw [inside,Wave.InnerQuota.credit,Wave.InnerQuota.measured r (by decide)]
  rfl

theorem reused {i : I} (small : d.val ≤ 2) (old : exposed (a i) w s d)
    (quiet : (event (a i) w (s+d.val+1)).arrival ≠ true) :
    inside a w s d i ≤ (if d.val=2 then 4 else 0) := by
  by_cases e : 0 < inside a w s d i
  · unfold inside at *
    obtain ⟨j,h,x,m,u,v⟩ := Wave.InnerQuota.point e
    change markAt (a i) w (s+d.val) j x at m
    rcases v with v|⟨rfl,rfl⟩
    · have := clash old m v (by omega)
      have ej : j=7 := by omega
      subst j
      have b := Wave.InnerQuota.bound (i:=7) (x:=x) (by decide)
      rw [u,if_pos (show d.val=2 by omega)]
      omega
    exact (zeroNotExposed m quiet old).elim
  omega
#print axioms firstFree
#print axioms reused
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
