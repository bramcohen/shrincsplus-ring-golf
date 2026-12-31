import ImageStreamChunks2752
import Alias29Images
import SignImage2752
namespace Alias29.Streams
open Alias29.Images
set_option maxHeartbeats 120000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000

theorem signer_eq : Alias29.U2752.Signer.code =
    ((chunks.take 124).flatMap (unpack 32 64)) ++
    ((chunks.drop 124).flatMap (unpack 32 28)) := by rfl
#print axioms signer_eq

theorem mappedSigner_eq : Alias29.U2752.Signer.code = mappedSigner := signer_eq
#print axioms mappedSigner_eq
end Alias29.Streams
