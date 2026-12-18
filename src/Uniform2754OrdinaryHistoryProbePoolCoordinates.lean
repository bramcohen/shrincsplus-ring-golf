import Uniform2754OrdinaryHistoryProbePoolGain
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


local instance coordProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} [Fintype J] {v : J → ℚ} {rho : Ranks J} {w : Path}
    {B : Finset Probe}

def frameCenter (w : Path) (t : ℕ) (a : Rim.Message) (x : RimArithmetic.Word) (u : ℚ) :=
  affine (labeled w t a.program) x u

def frameGain (w : Path) (t A : ℕ) (a : Rim.Message) (x : RimArithmetic.Word) (u y : ℚ) :=
  ((A:ℚ)-a.count)/256+y+primary (labeled w t a.program) x u/256

theorem coordinates (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (law : helperLaw v rho) (a b : Rim.Message) (l : a.program.length=4) (r : b.program.length=4) :
    let e : Rim.Key := (Rim.join a b,B)
    let g := (base w rho B:ℚ)/1020
    let m := frameCenter w 40 b (four rho.goal 40) g
    let z := frameGain w 40 56 b (four rho.goal 40) g
      (((Rim.five rho w b.last B:ℚ)/1020)/256)
    Rim.centerCount v rho w e / 256 = frameCenter w 36 a (four rho.goal 36) m ∧
    Rim.score v rho w e / 256 = frameGain w 36 179 a (four rho.goal 36) m z := by
  dsimp only
  refine ⟨centerWord law guard l r _ rfl rfl,?_⟩
  have x := gainPrimary (w:=w) guard b.last l le_rfl (by decide) (firstLaw law guard r)
  have y := gainPrimary (w:=w) guard b.last r (by decide) (by decide) (finalLaw law guard)
  rw [List.append_nil] at y
  simp only [Rim.score,Rim.join,x,show 36+4=40 by decide,y,Rim.gains,Nat.cast_add,
    frameCenter,frameGain]
  ring

#print axioms coordinates
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
