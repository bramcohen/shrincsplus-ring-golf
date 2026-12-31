import LeafAllGroup
import TreeLeafPrf2752
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000
def prologue : Mode → Word | .keygen => 5956 | .sign => 24068
theorem prf_at (m : Mode) : CodeAt m.image (prologue m) TreeLeaf.code := by
 cases m with
 | keygen => exact TreeLeaf.keygen_at
 | sign => exact TreeLeaf.signer_at
variable {m : Mode} {s t : MachineState} {g : Nat} {seed : BitVec 128}
 {answers : List (BitVec 256)}
theorem CoeffEntry.of_prf (q : TreeLeaf.Coefficients (prologue m) s g answers) :
  CoeffEntry m s g := by
 have pc : prologue m + 184 = LeafPoly.coefficient (signed m) := by cases m <;> rfl
 have ptr : TreeLeaf.dst (TreeLeaf.calls g) = LeafPoly.limb (limbs g) := by
  unfold TreeLeaf.dst TreeLeaf.calls LeafPoly.limb limbs TreeLeaf.size LeafMark.size
  congr 1
  omega
 exact ⟨⟨⟨q.answers, q.radix, q.middle, q.high, q.divisor⟩,
  q.pc.trans pc, q.src, q.stop.trans ptr, q.coefs, q.digits⟩,
  q.triples, q.leaf, q.zero, q.leaves, q.bytes, q.position⟩
end Alias29.U2752.LeafAll
