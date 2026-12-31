import Images2752
import Alias29StartDiv
import DrawResidualWords
import VerificationDrawEstimate
import Uniform2752Draw
import Uniform2752Unrank

/-! The HT0 offer callback, from the answer through the two return
links to the shared digit loop. Each slice comes from the signer. -/
namespace Alias29.U2752.Signer.OfferZero
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

abbrev program := images2752.image .sign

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

abbrev estimate.res : Result := eval% ((symRun {} (region 0x2134 38) 4096 38).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem estimate : (symRun {} (region 0x2134 38) 4096 38) = some estimate.res := Eq.refl (some estimate.res)
#print axioms estimate
abbrev adjust.res : Result := eval% ((symRun {} (region 0x21d8 5) 4096 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem adjust : (symRun {} (region 0x21d8 5) 4096 5) = some adjust.res := Eq.refl (some adjust.res)
#print axioms adjust
abbrev cutoff.res : Result := eval% ((symRun {} (region 0x21ec 5) 4096 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem cutoff : (symRun {} (region 0x21ec 5) 4096 5) = some cutoff.res := Eq.refl (some cutoff.res)
#print axioms cutoff
abbrev carry.res : Result := eval% ((symRun {} (region 0x2200 5) 4096 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem carry : (symRun {} (region 0x2200 5) 4096 5) = some carry.res := Eq.refl (some carry.res)
#print axioms carry
abbrev hit.res : Result := eval% ((symRun {} (region 0x221c 5) 4096 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem hit : (symRun {} (region 0x221c 5) 4096 5) = some hit.res := Eq.refl (some hit.res)
#print axioms hit
abbrev bucket.res : Result := eval% ((symRun {} (region 0x2230 4) 4096 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem bucket : (symRun {} (region 0x2230 4) 4096 4) = some bucket.res := Eq.refl (some bucket.res)
#print axioms bucket
abbrev advance.res : Result := eval% ((symRun {} (region 0x224c 7) 4096 7).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem advance : (symRun {} (region 0x224c 7) 4096 7) = some advance.res := Eq.refl (some advance.res)
#print axioms advance
abbrev prepareDiv.res : Result := eval% ((symRun {} (region 0x2268 3) 4096 3).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem prepareDiv : (symRun {} (region 0x2268 3) 4096 3) = some prepareDiv.res := Eq.refl (some prepareDiv.res)
#print axioms prepareDiv
abbrev prepareLeft.res : Result := eval% ((symRun {} (region 0x2278 4) 4096 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem prepareLeft : (symRun {} (region 0x2278 4) 4096 4) = some prepareLeft.res := Eq.refl (some prepareLeft.res)
#print axioms prepareLeft
abbrev prepareRight.res : Result := eval% ((symRun {} (region 0x228c 3) 4096 3).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem prepareRight : (symRun {} (region 0x228c 3) 4096 3) = some prepareRight.res := Eq.refl (some prepareRight.res)
#print axioms prepareRight

#print axioms divAt
end Alias29.U2752.Signer.OfferZero
