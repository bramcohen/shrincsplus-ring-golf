import Uniform2754OrdinaryHistoryProbePoolSample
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


local instance drawProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} [Fintype J] {v : J → ℚ} {r : Routing J} {d : Targets J}
    {y z : List Bool} {B : Finset Probe}

theorem actual (a : Aligned d v r) (hy : y ∈ Seam.Tree.words 4) (hz : z ∈ Seam.Tree.words 4)
    (D E : Finset Probe) (c : Col) (hb : B ∈ guardSet.powerset) (i j : UnitRank) :
    let w := d.last y z c
    let rho := r y z c i j
    let e := combined w D E B
    let f := d.domainLaw (fun _ => 0)
    Rim.centerCount v rho w e / 256 = f.center (draw y z D E c B i j) ∧
    Rim.score v rho w e / 256 = f.active (draw y z D E c B i j) := by
  let w := d.last y z c
  let x := Rim.half w 36 (fun _ => 0) D
  let q := Rim.half w 40 x.last E
  have guard : ∀ p ∈ B,∀ k,Rim.future k p := by
    intro p hp k
    obtain ⟨l,_,rfl⟩ := mem_image.mp ((mem_powerset.mp hb) hp)
    trivial
  have l : x.program.length=4 := Rim.compiledLength _ _ _ _ _
  have m : q.program.length=4 := Rim.compiledLength _ _ _ _ _
  have front : bits w 36 4=bits (d.first y) 36 4 := (a.front y hy z hz c).trans (d.early y hy).symm
  have back : bits w 40 4=bits (d.second y z) 40 4 :=
    (a.back y hy z hz c).trans (d.late y z hz).symm
  have u := coordinates (w:=w) guard (a.helper y z c i j) x q l m
  have g := guardCongr (B:=B) (a.last y z c i j) (a.col y z c i j) w q.last
  have ex : x=Rim.half (d.first y) 36 (fun _ => 0) D := bitsCompile front _ _
  have eq : q=Rim.half (d.second y z) 40 x.last E := bitsCompile back _ _
  simp only [frameCenter,frameGain,a.low,a.high,g.1,g.2] at u
  rw [bitsLabels (w:=w) (a:=d.first y) (t:=36) x.program (by rw [l];exact front),
      bitsLabels (w:=w) (a:=d.second y z) (t:=40) q.program (by rw [m];exact back)] at u
  generalize h : Rim.join x q = e at u
  rw [eq,ex] at u
  rw [←h] at u
  exact u

#print axioms actual
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
