import RootPackSteps
import Keygen2752
import OutputStores2752

/-! The keygen continuation after the third one-block call. Store
the two live result registers to the 2,752 layout, set up a successful
HALT, and exhibit the final ECALL for Keygen.FinalPath. -/

namespace Alias29.U2752.RootPack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Startup Alias29.Images.Pk

/-- SD x13, 32(x0) and SD x14, 40(x0), then set x5 and x10
to 1 and 0 respectively. -/
def haltCode : List (BitVec 32) :=
  [0x02d03023, 0x02e03423, 0x00100293, 0x00000513, 0x00000073]

abbrev publish.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 1#64), r10 := (.c 0#64) }, [(⟨none, 40#64⟩, (.reg .x14)), (⟨none, 32#64⟩, (.reg .x13))], []⟩, (.c 0x1010#64), .endOfCode, 4, 4⟩
theorem publish : (symRun ⟨true⟩ (haltCode.take 4) 4096#64 5) = some publish.res := by rfl

variable {sub : Submission} {base : Word}

theorem finish {s : MachineState} {pk : PublicKey}
    (halt : CodeAt (sub.image .keygen) base haltCode) (at32 : sub.layout.publicKey = 32)
    (here : s.pc = base) (lo : s.getReg .x13 = pk.extractLsb' 0 64)
    (hi : s.getReg .x14 = pk.extractLsb' 64 64) :
    ∃ t, Steps (sub.image .keygen) s 4 4 t ∧ Keygen.Written sub t pk := by
  have pre : CodeAt (sub.image .keygen) base (haltCode.take 4) := by
    simpa using CodeAt.sub halt 0 4 (by decide)
  have st := symRun_reloc publish rfl pre s here trivial
  rw [bv_reloc_eq base (publish.res.pc.eval s) 16 rfl] at st
  let t := publish.res.st.toState s (base + 16)
  have op : fetch (sub.image .keygen) t = some (.base .ECALL) := by
    rw [CodeAt.fetch_at halt 4 0x00000073 rfl t rfl]
    rfl
  refine ⟨t, st, op, rfl, rfl, ?_⟩
  rw [at32]
  apply (Pack.read_iff t 32 2 pk (by decide) (by decide)).mpr
  intro j hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact lo
  · exact hi

/-- 49 cycles for packing and four for the public-key stores and
exit setup. The final ECALL remains to be charged by Keygen.Local. -/
theorem finalPath {budget : Nat}
    (hc : CodeAt (sub.image .keygen) base code)
    (halt : CodeAt (sub.image .keygen) (base + 136) haltCode)
    (at32 : sub.layout.publicKey = 32) (room : 53 ≤ budget)
    (s : MachineState) (p : Node × Node) (z : BitVec 256)
    (here : s.pc = base) (ptr : s.getReg .x12 = 4160)
    (residue : s.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2))
    (five : s.getReg .x21 = 5)
    (ans : ∀ i < 4, s.getMem (4160 + BitVec.ofNat 64 (8*i)) = z.extractLsb' (64*i) 64) :
    Keygen.FinalPath sub s (pure (pkRootOf p z)) 0 budget := by
  obtain ⟨t, st, pc, out, _⟩ := run hc s p z here ptr residue five ans
  obtain ⟨_, step, result⟩ := finish halt at32 pc out.regLow out.regHigh
  exact .finish (st.trans step) room result

#print axioms finish
#print axioms finalPath
end Alias29.U2752.RootPack
