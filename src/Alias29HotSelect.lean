import Alias29HotBridge
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Alias29.Digest
set_option maxHeartbeats 80000
set_option maxRecDepth 2500
structure Filter where
 lo : Fin 108098
 hi : Fin 108098
 disabled : Fin 412 → Bool
 filled : Fin 412 → Fin 512 → Bool
end Alias29.Images.Hot
