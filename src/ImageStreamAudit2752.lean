import ImageStreamFields2752
import Alias29Images
namespace Alias29.Streams
open Alias29.Images
set_option maxHeartbeats 120000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000

theorem ms_eq : ms = unpack 8 4480 (fields.getD 0 0) := by rfl
#print axioms ms_eq

theorem ro_eq : ro = unpack 8 1424 (fields.getD 1 0) := by rfl
#print axioms ro_eq

theorem top_eq : top = unpack 8 128 (fields.getD 2 0) := by rfl
#print axioms top_eq

theorem kg_eq : Keygen.code = unpack 32 1357 (fields.getD 3 0) := by rfl
#print axioms kg_eq

theorem sign_eq : Sign.code = unpack 32 3322 (fields.getD 4 0) := by rfl
#print axioms sign_eq

theorem verify_eq : Verify.code = unpack 32 1843 (fields.getD 5 0) := by rfl
#print axioms verify_eq
end Alias29.Streams
