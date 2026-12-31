import Uniform2754ImagesBias
namespace Alias29.U2754.Images
open Alias29.Images.FieldTree Alias29.Images.Tree
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
def trees : Fin 4 → ℕ := ![1024*512*412,512*412,412,1]
abbrev Packet := (i : Fin 4) × Fin (trees i) × Fin (nGrps i.val)
end Alias29.U2754.Images
