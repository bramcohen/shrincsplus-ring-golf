import Alias29StartBase
import KeygenImage2752
import SignImage2752
import WordMem
namespace Alias29.U2752.TopBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 800000
def code : List (BitVec 32) :=
 [0x00039863, 0x000e0213, 0x00100393, 0xd79ff06f, 0x00426403, 0x02822623,
  0x01026403, 0x02041663, 0x00026403, 0x00426483, 0x03026683, 0x00947a63,
  0x0086a023, 0x02040413, 0x00468693, 0xff1ff06f, 0x02d22a23, 0x0880006f,
  0x00200393, 0x01026e03, 0x030e6e83, 0x034e6f03, 0x07eefa63, 0x070e6f83,
  0x074e6403, 0x068ff063, 0x000ee883, 0x000fe903, 0x004f8f93, 0x0188e403,
  0x01896483, 0xfe9412e3, 0x08620863, 0x00026403, 0x02c26483, 0xe89472e3,
  0x01046683, 0x01169663, 0x01446683, 0x01268663, 0x02040413, 0xfe9ff06f,
  0x03426483, 0x0084a023, 0x00448493, 0x02922a23, 0x03826403, 0xfa84e2e3,
  0x00c0006f, 0x004e8e93, 0xf91ff06f, 0x06620263, 0x03026403, 0x03426483,
  0x00040693, 0x02947063, 0x00046703, 0x00440413, 0x01c76783, 0xfe0798e3,
  0x00e6a023, 0x00468693, 0xfe5ff06f, 0x02d22a23, 0xfc020213, 0xf46202e3,
  0x00100393, 0xc79ff06f]
abbrev w (n : Nat) := BitVec.ofNat 64 n
def read (s : MachineState) (n : Nat) := (s.getWord32 (w n)).toNat
variable {s t u : MachineState} {b k n v : Nat}
variable {im : Image} {p : Word}
end Alias29.U2752.TopBatch
