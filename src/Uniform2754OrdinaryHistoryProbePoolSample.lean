import Uniform2754OrdinaryHistoryProbePoolCoordinates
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


local instance sampleProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} [Fintype J] {v : J → ℚ} {rho sigma : Ranks J}
    {B : Finset Probe}

omit [Fintype J] in
theorem guardCongr (h : rho.last=sigma.last) (g : rho.column=sigma.column)
    (w : Path) (U : Rim.Span) :
    base w rho B = base w sigma B ∧ Rim.five rho w U B=Rim.five sigma w U B := by
  have e (z : Rim.StampKey w) (c : PhysicalRanks.Column) :
      Rim.atGuard rho w z c=Rim.atGuard sigma w z c := by
    funext q
    cases q <;> simp only [Rim.atGuard,h,g]
  constructor
  · simp only [base,h,g]
  simp only [Rim.five,Rim.available,Rim.blankCols,e]

abbrev UnitRank := Fin 2025
abbrev Col := PhysicalRanks.Column
abbrev Routing (J : Type) := List Bool → List Bool → Col → UnitRank → UnitRank → Ranks J

structure Aligned (d : Targets J) (v : J → ℚ)
    (r : List Bool → List Bool → Col → UnitRank → UnitRank → Ranks J) : Prop where
  front : ∀ y ∈ Seam.Tree.words 4,∀ z ∈ Seam.Tree.words 4,∀ c,bits (d.last y z c) 36 4=y
  back : ∀ y ∈ Seam.Tree.words 4,∀ z ∈ Seam.Tree.words 4,∀ c,bits (d.last y z c) 40 4=z
  helper : ∀ y z c i j,helperLaw v (r y z c i j)
  low : ∀ y z c i j,four (r y z c i j).goal 36=digitsLast i.val
  high : ∀ y z c i j,four (r y z c i j).goal 40=digitsLast j.val
  last : ∀ y z c i j,(r y z c i j).last=(d.rank y z c).last
  col : ∀ y z c i j,(r y z c i j).column=(d.rank y z c).column

def draw (y z : List Bool) (D E : Finset Probe) (c : Col) (B : Finset Probe)
    (i j : UnitRank) : FullDraw :=
  ⟨⟨y,D⟩,⟨⟨z,E⟩,(c,B),j⟩,i⟩

omit [Fintype J] in
theorem fullWeight (d : Targets J) (y z : List Bool) (D E : Finset Probe) (c : Col)
    (B : Finset Probe) (i j : UnitRank) :
    (d.domainLaw (fun _ => 0)).weight (draw y z D E c B i j) =
    (-1:ℚ)^D.card*((-1:ℚ)^E.card*((-1:ℚ)^B.card/1020)/32400)/32400 := rfl

#print axioms fullWeight
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
