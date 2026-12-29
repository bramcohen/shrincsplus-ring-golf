import SignLogCapSeek2752

/-! The capped HT2 engine from seek (0x4f2c) to the return at 0x541c, and
symbolic blocks for the cut points of the search beyond the shared seek
steps: the leaf record, the pair hash, the record build, the twin scan and
the record return. See docs/reduction/SignLogCapSearch2752.md. -/

namespace Alias29.U2752.CapEngine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc out)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

def engine : List (BitVec 32) :=
  [0x00620c63, 0x00426403, 0x00826483, 0x2a947863, 0x01026403, 0x0e040863,
   0x01826683, 0x0016f713, 0x00671793, 0x01026403, 0x00f404b3, 0x0407c793,
   0x00f40433, 0x01c26803, 0x02081463, 0x0a039063, 0x00048213, 0xfbdff06f,
   0x00020493, 0x01426203, 0x01826683, 0x0016f713, 0x0404c413, 0x00046803,
   0x0004ea03, 0x0016da93, 0x005a9a93, 0x015a0a33, 0x00046b03, 0x015b0b33,
   0x00571a93, 0x015b0b33, 0x00038c63, 0x02c4ea83, 0x055a7263, 0x02c46a83,
   0x015b6463, 0x000a8b13, 0xc55fe0ef, 0x03687863, 0x01886b83, 0x02080813,
   0xff7a9ae3, 0x01022e23, 0x00071863, 0x000a0893, 0xfe080913, 0x1100006f,
   0xfe080893, 0x000a0913, 0x1040006f, 0x00168693, 0x00d22c23, 0x00022e23,
   0xf29ff06f, 0x00046803, 0x02c46a03, 0x410a0a33, 0x02c4ea83, 0x015a0a33,
   0x0004ea83, 0x415a0a33, 0x005a5a13, 0x1d46f063, 0xf61ff06f, 0x02826403,
   0x02023483, 0x00426883, 0x00026903, 0x412888b3, 0x0058d893, 0x02189913,
   0x0124e4b3, 0x00043683, 0x00d53823, 0x00843683, 0x00d53c23, 0x01043683,
   0x02869693, 0x00d4e4b3, 0x01843683, 0x02d53023, 0x02043683, 0x02d53423,
   0x02843683, 0x02969693, 0x00d4e4b3, 0x03043683, 0x02d53823, 0x03843683,
   0x02d53c23, 0x04043683, 0x02a69693, 0x00d4e4b3, 0x00953023, 0x00000073,
   0x01849493, 0x0184d493, 0x40048493, 0x40048493, 0x00953023, 0x00063403,
   0x00853823, 0x00863403, 0x00853c23, 0x01063403, 0x02853023, 0x01863403,
   0x02853423, 0x02053823, 0x02053c23, 0x00000073, 0x00000913, 0x03700993,
   0x0400006f, 0x24620063, 0x02023403, 0x00853023, 0x0008b403, 0x00853823,
   0x0088b403, 0x00853c23, 0x00093403, 0x02853023, 0x00893403, 0x02853423,
   0x02053823, 0x02053c23, 0x00000073, 0x03800993, 0x00063683, 0x00863703,
   0x01063783, 0x03b7f7b3, 0x013797b3, 0x04000813, 0x41380833, 0x01071733,
   0x01075733, 0x00e7e7b3, 0x00426403, 0x00d43023, 0x00f43423, 0x01142823,
   0x01242a23, 0x01426483, 0x00c4e483, 0xfff00813, 0x02987833, 0x00180813,
   0x02987833, 0x02e80833, 0x0296f9b3, 0x01380833, 0x02987833, 0x01042c23,
   0x00042e23, 0xab5fe0ef, 0x02880663, 0x00083983, 0x00d99e63, 0x00883983,
   0x00f99a63, 0x00100d13, 0x01a82e23, 0x01a42e23, 0x00c0006f, 0x02080813,
   0xfd9ff06f, 0x02040813, 0x01022223, 0xd8038ee3, 0xfff38813, 0xd40806e3,
   0x0ec0006f, 0x22c0006f, 0x220d1463, 0x000e0213, 0x00100393, 0xd35ff06f,
   0x00426403, 0x02822623, 0x01026403, 0x02041663, 0x00026403, 0x00426483,
   0x03026683, 0x00947a63, 0x0086a023, 0x02040413, 0x00468693, 0xff1ff06f,
   0x02d22a23, 0x0c40006f, 0x00200393, 0x01026e03, 0x030e6e83, 0x034e6f03,
   0x0beef863, 0x070e6f83, 0x074e6403, 0x088ffe63, 0x000ee883, 0x000fe903,
   0x004f8f93, 0x0188e403, 0x01896483, 0xfe9412e3, 0x02621e63, 0x01836683,
   0x000e6403, 0x00168493, 0x0014d493, 0x00549493, 0x008484b3, 0x0a98f863,
   0x040e6403, 0x00068493, 0x0014d493, 0x00549493, 0x008484b3, 0x08997c63,
   0xfa9ff06f, 0x08620863, 0x00026403, 0x02c26483, 0xe49472e3, 0x01046683,
   0x01169663, 0x01446683, 0x01268663, 0x02040413, 0xfe9ff06f, 0x03426483,
   0x0084a023, 0x00448493, 0x02922a23, 0x03826403, 0xf684e4e3, 0x00c0006f,
   0x004e8e93, 0xf55ff06f, 0x12620063, 0x03026403, 0x03426483, 0x00040693,
   0x02947063, 0x00046703, 0x00440413, 0x01c76783, 0xfe0798e3, 0x00e6a023,
   0x00468693, 0xfe5ff06f, 0x02d22a23, 0xfc020213, 0xf06204e3, 0x00100393,
   0xbf9ff06f, 0x0101e403, 0x0c040c63, 0xfff40413, 0x0081a823, 0x0041bc23,
   0x0261b023, 0x0271b423, 0x0311b823, 0x0321bc23, 0x05a1b023, 0x05b1b423,
   0x05c1b823, 0x05d1bc23, 0x07e1b023, 0x07f1b423, 0x0081b583, 0x0008b603,
   0x0088b683, 0x00093783, 0x00893803, 0x00003437, 0x16c400e7, 0x000b21b7,
   0x0181b203, 0x0201b303, 0x0281b383, 0x0301b883, 0x0381b903, 0x0401bd03,
   0x0481bd83, 0x0501be03, 0x0581be83, 0x0601bf03, 0x0681bf83, 0xffc50493,
   0x04048863, 0x02051663, 0x0101e403, 0x04040263, 0x00000293, 0x00002537,
   0x04000593, 0x04050613, 0x0081b403, 0x00853423, 0xe60390e3, 0xb3dff06f,
   0x00039463, 0x000d1e63, 0x0008b603, 0x0088b683, 0x00093783, 0x00893803,
   0x00100513, 0x0080006f, 0x00000513, 0x0001b083, 0x00008067]

theorem engine_length : engine.length = 317 := by decide

theorem engine_at : CodeAt SignerLog.image 0x4f2c engine :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem seek_prefix : (engine.take 65) = LogHeap.Seek.words .ht2 := by decide

def part (i n : Nat) := (engine.drop i).take n

-- Hash calls are words 95, 111 and 128; each block stops before its ECALL.
-- Blocks that load after a store to another base register need noAlias; their
-- obligations then include the address inequalities.

shrincs_block orient := symRun {} (part 44 1) 0x1000 1
shrincs_block leafLoad := symRun {noAlias := true} (part 65 30) 0x1000 30
shrincs_block leafPad := symRun {noAlias := true} (part 96 15) 0x1000 15
shrincs_block leafLimbs := symRun {} (part 112 3) 0x1000 3
shrincs_block rootPair := symRun {} (part 115 1) 0x1000 1
shrincs_block pairLoad := symRun {noAlias := true} (part 116 12) 0x1000 12
shrincs_block pairLimbs := symRun {} (part 129 1) 0x1000 1
shrincs_block build := symRun {noAlias := true} (part 130 27) 0x1000 27
shrincs_block twinEnd := symRun {} (part 158 1) 0x1000 1
shrincs_block twinLo := symRun {} (part 159 2) 0x1000 2
shrincs_block twinHi := symRun {} (part 161 2) 0x1000 2
shrincs_block twinMark := symRun {noAlias := true} (part 163 4) 0x1000 4
shrincs_block twinNext := symRun {} (part 167 2) 0x1000 2
shrincs_block finish := symRun {} (part 169 3) 0x1000 3
shrincs_block toMiss := symRun {} (part 175 1) 0x1000 1

variable {im : Image} {i n : Nat} {r : Result} {s : MachineState}

variable {base : Word} {xs : List (BitVec 32)}

/-- A block of the engine at any placement whose words agree on it. -/
theorem segment {cfg : Config} (c : CodeAt im base xs) (len : xs.length = 317)
    (same : (xs.drop i).take n = part i n)
    (run : symRun cfg (part i n) 0x1000 n = some r)
    (indep : allPcIndep (part i n) = true) (bound : i+n ≤ 317)
    (pc : s.pc = loc base i) (valid : r.obligs s) :
    Steps im s r.steps r.cycles (out base i r s) := by
  have at_ : CodeAt im (loc base i) (part i n) := by
    rw [← same]
    exact CodeAt.sub c i n (len ▸ bound)
  exact symRun_reloc run indep at_ s pc valid

/-- Word 157 calls the indexed Append routine at 0x3c54. -/
theorem appendCall (c : CodeAt im 0x4f2c engine) (pc : s.pc = 0x51a0) :
    Steps im s 1 1 ((s.setReg .x1 0x51a4).setPC 0x3c54) := by
  refine LogHeads.Append.one (m := .jal .x1 (0x3c54 - 0x51a0))
    (c.fetch_at 157 _ rfl s (by rw [pc]; rfl)) rfl rfl ?_
  rw [Micro.exec,pc]
  rfl

#print axioms engine_at
#print axioms seek_prefix
#print axioms segment
#print axioms appendCall
end Alias29.U2752.CapEngine
