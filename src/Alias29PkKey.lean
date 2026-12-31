import Alias29PkMerge
namespace Alias29.Images.Pk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup
set_option maxRecDepth 6400
set_option linter.unusedSimpArgs false
def CODE_kg_start := unpack 32 34 Sections.CODE_kg_start
def CODE_kg_root := unpack 32 84 Sections.CODE_kg_root
abbrev PK (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)
shrincs_block k0 := symRun {} ((CODE_kg_start.drop 0).take 8) (PK 0) 40
shrincs_block k8 := symRun {} ((CODE_kg_start.drop 8).take 2) (PK 8) 40
shrincs_block k10 := symRun ⟨true⟩ ((CODE_kg_start.drop 10).take 6) (PK 10) 40
shrincs_block k16 := symRun {} ((CODE_kg_start.drop 16).take 11) (PK 16) 40
shrincs_block k27 := symRun {} ((CODE_kg_start.drop 27).take 1) (PK 27) 40
shrincs_block k28 := symRun ⟨true⟩ ((CODE_kg_start.drop 28).take 5) (PK 28) 40
shrincs_block k82 := symRun ⟨true⟩ ((CODE_kg_root.drop 82).take 2) (Pk.pc Keygen.PC_CODE_kg_root 82) 40
end Alias29.Images.Pk
