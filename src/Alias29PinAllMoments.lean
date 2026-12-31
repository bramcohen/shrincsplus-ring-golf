import Alias29PinAllMasks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
def moment8 (k j u v : ℕ) (b : Fin 11) (m : Masks.Mask) :=
 avg fun a : Rank8 b =>
  let f := rate4 b.val a m
  select8 (partA8 f) (partB8 f) k u * select8 (partX8 f) (partY8 f) j v
def back8 (d i l : ℕ) (n : Masks.Mask) :=
 ∑ j ∈ range (l+1),∑ u ∈ range (i+1),∑ v ∈ range (j+1),
   ((l.choose j:ℚ)*moment8 i j u v 10 n) * terminalPrice8 d (u+v) (l-j)
def mix8 (k h : ℕ) (m n : Masks.Mask) :=
 ∑ j ∈ range (h+1),∑ u ∈ range (k+1),∑ v ∈ range (j+1),
   ((h.choose j:ℚ)*moment8 k j u v 9 m) * back8 (degree4 m+degree4 n) (u+v) (h-j) n
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
