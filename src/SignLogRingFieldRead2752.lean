import SignLogRingDigits2752
import SignLogRingConstants2752
import Alias29FieldMeta
import Alias29CheckBridge

/-! Equal four-limb answers give the same route tail and all the
digit bytes read by the ring, even with distinct old scratch words. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Images
open Alias29.U2752.Signer.Scan.Stores.RingMeta (digitAt)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {s t : MachineState} {a : BitVec 256}

theorem suffix_tail (base : Word) (s : MachineState) :
    (Fields.suffix0 base s).getMem 4360 = Fields.routeWord s := rfl

theorem suffix_bits (base : Word) (x : Check.Words s a) (y : Check.Words t a) :
    (Fields.suffix0 base t).getMem 4360 = (Fields.suffix0 base s).getMem 4360 := by
  rw [suffix_tail,suffix_tail,Fields.routeWord,Fields.routeWord,
    x.1,x.2.1,x.2.2.1,x.2.2.2,y.1,y.2.1,y.2.2.1,y.2.2.2]

theorem suffix_byte (base : Word) (x : Check.Words s a) (y : Check.Words t a)
    (cs : FieldConstants s) (ct : FieldConstants t) (i : ℕ) (hi : i < 47) :
    (Fields.suffix0 base t).getByte (digitAt i) =
      (Fields.suffix0 base s).getByte (digitAt i) := by
  have fr : Fields.front t = Fields.front s := by
    rw [Fields.front,Fields.front,y.2.1,x.2.1]
  have md : Fields.mid t = Fields.mid s := by
    unfold Fields.mid Fields.limbW Fields.limbZ
    rw [y.2.2.1,y.2.2.2,x.2.2.1,x.2.2.2]
  change extractByte ((Fields.suffix0 base t).mem (alignToDword (digitAt i))) (byteOffset (digitAt i)) =
    extractByte ((Fields.suffix0 base s).mem (alignToDword (digitAt i))) (byteOffset (digitAt i))
  rw [Fields.collect base t ct.alphabet ct.divisor,Fields.collect base s cs.alphabet cs.divisor,fr,md]
  exact seq_byte _ _ _ _ i hi

#print axioms suffix_tail
#print axioms suffix_bits
#print axioms suffix_byte
end Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits
