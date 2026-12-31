import VerifierImageChains
import VerifierPathDigits
import VerifyDigestPaths
namespace Alias29.U2752.Verifier
open ShrincsGolf ShrincsGolf.Riscv
set_option autoImplicit false
def code : Code :=
 entry ++ position ++ ringDigits ++ unpack ++ ring ++ owner ++ layers ++ top ++ compareKey
def image : Image := ⟨code, data⟩
open ShrincsGolfCandidate.M167_2832.Machine.Rv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
theorem lengths :
 [entry, position, ringDigits, unpack, ring, owner, layers, top, compareKey].map List.length =
 [74, 84, 282, 160, 231, 189, 956, 69, 79] := by decide +kernel
theorem total : image.code.length = 2124 := by
 have a := lengths
 simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at a
 rcases a with ⟨a,b,c,d,e,f,g,h,i⟩
 simp only [image, code, List.length_append,a,b,c,d,e,f,g,h,i]
theorem facts : image.byteSize = 114992 ∧ dataBase image = base := by
 rw [Image.byteSize, total, dataBase, show image.data = data from rfl, data_size.1]
 decide
theorem valid : image.Valid size layout := by
 have h : image.byteSize < MAX_PROGRAM_BYTES := by rw [facts.1]; decide
 exact ⟨h, layout_valid image h⟩
theorem tables (kg sg : Image) (input : ShrincsGolf.Input size .verify) :
  RankFront.Loaded (initialState (submission kg sg image) .verify input) :=
 RankFront.initial kg sg (vf := image) input valid.1 (before := before) rfl
  (by rw [before_size.2.2.2.2])
#print axioms lengths
#print axioms total
#print axioms facts
#print axioms valid
#print axioms tables
end Alias29.U2752.Verifier
