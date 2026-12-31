import Uniform2754OrdinaryHistoryProbePoolSilent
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
local instance poolRankProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
open RimArithmetic (Word)
variable {J : Type} {rho : Ranks J} (w : Path) (d : Rim.Draw J)
variable {B : Finset Probe} {t i : ℕ} {L : List Rim.Label} {x y : RimArithmetic.Word}
def four (f : ℕ → ℕ) (t : ℕ) : RimArithmetic.Word :=
 List.ofFn (fun i : Fin 4 => f (t+i.val))
variable (rho : Ranks J) {T : List Rim.Label}
end Seam.Pool
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
variable {J : Type} [Fintype J] (v : J → ℚ) (rho : Ranks J)
def avg (f : RimArithmetic.Word → ℚ) :=
 (RimArithmetic.words.map fun z => (z.2:ℚ) * f z.1).sum / 2025
def helperLaw : Prop := ∀ f : RimArithmetic.Word → RimArithmetic.Word → ℚ,
 (∑ j,v j * f (four (rho.helper j) 36) (four (rho.helper j) 40)) =
 avg (fun x => avg (f x))
end Seam.Pool
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
local instance poolWordProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} [Fintype J] {v : J → ℚ} {rho : Ranks J} {w : Path}
 {L T : List Rim.Label} {B : Finset Probe}
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
