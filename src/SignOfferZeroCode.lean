import Images2752
import Alias29StartDiv
import DrawResidualWords
import VerificationDrawEstimate
import Uniform2752Draw
import Uniform2752Unrank

set_option debug.skipKernelTC false

/-! The HT0 offer callback, from the answer through the two return
links to the shared digit loop. Each slice comes from the signer. -/
namespace Alias29.U2752.Signer.OfferZero
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

abbrev program := legacy2752.image .sign

def region (pc : Word) (n : Nat) :=
  (program.code.drop ((pc.toNat - 0x1000) / 4)).take n

theorem at_region (pc : Word) (n : Nat)
    (lo : 0x1000 ≤ pc.toNat) (al : pc.toNat % 4 = 0)
    (h : (pc.toNat - 0x1000) / 4 + n ≤ 7964) : CodeAt program pc (region pc n) := by
  have len : program.code.length = 7964 := Signer.code_length
  refine ⟨lo, al, ?_, List.take_prefix _ _⟩
  rw [region,List.length_take,List.length_drop,len]
  omega

theorem divAt : CodeAt program 0x151c Alias29.Images.Startup.CODE_divmod_128_64 :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

shrincs_block estimate := symRun {} (region 0x2134 38) 4096 38
shrincs_block adjust := symRun {} (region 0x21d8 5) 4096 5
shrincs_block cutoff := symRun {} (region 0x21ec 5) 4096 5
shrincs_block carry := symRun {} (region 0x2200 5) 4096 5
shrincs_block hit := symRun {} (region 0x221c 5) 4096 5
shrincs_block bucket := symRun {} (region 0x2230 4) 4096 4
shrincs_block advance := symRun {} (region 0x224c 7) 4096 7
shrincs_block prepareDiv := symRun {} (region 0x2268 3) 4096 3
shrincs_block prepareLeft := symRun {} (region 0x2278 4) 4096 4
shrincs_block prepareRight := symRun {} (region 0x228c 3) 4096 3

#print axioms divAt
end Alias29.U2752.Signer.OfferZero
