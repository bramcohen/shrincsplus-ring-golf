import SignImage2752
import KeygenImage2752
import Alias29StartBase
import Alias29RvPath

/-! HT3 leaf entry, chain marks and endpoints from the two deployed
images. Only the signer advances the two arrays of retained marks. -/

namespace Alias29.U2752.LeafMark
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 18500
set_option maxHeartbeats 1900000

inductive Mode where
  | keygen | sign
  deriving DecidableEq

namespace Mode
def image : Mode → Image
  | .keygen => Keygen.Image2752.image
  | .sign => Signer.image

def leaf : Mode → Word | .keygen => 6204 | .sign => 24316
def chain : Mode → Word | .keygen => 6212 | .sign => 24356
def mark : Mode → Word | .keygen => 6324 | .sign => 24468
def test : Mode → Word | .keygen => 6324 | .sign => 24488
def header : Mode → Word | .keygen => 6556 | .sign => 24720
def endpoint : Mode → Word | .keygen => 6632 | .sign => 24796
def group : Mode → Word | .keygen => 5984 | .sign => 24096
def tailPC : Mode → Word | .keygen => 6668 | .sign => 24832
end Mode

def startCode : List (BitVec 32) := [0x00000493, 0x00006e37]
def initCode : List (BitVec 32) :=
  [0x3b100313, 0x02430333, 0x00431c13, 0x00231313,
   0x00830a37, 0x014c0c33, 0x00e40a37, 0x01430333] ++ startCode

def loCode : List (BitVec 32) := [0x00dc3023, 0x00ec3423]
def incCode : List (BitVec 32) := [0x010c0c13, 0x00430313]
def keepCode := loCode ++ [0x00f32023] ++ incCode
def testCode : List (BitVec 32) := [0x137e8a63, 0x00d4ba13, 0x0e0a1063]
def headerCode : List (BitVec 32) :=
  [0x02879793, 0x021e9a13, 0x0147e7b3, 0x01e7e7b3, 0x00f53023, 0x00d53823, 0x00e53c23]
def replyCode : List (BitVec 32) :=
  [0x00063683, 0x00863703, 0x01063783, 0x03a7f7b3, 0x00771713, 0x00775713,
   0x03979a13, 0x01476733, 0x0077d793, 0x001e8e93]
def endCode : List (BitVec 32) :=
  [0x01800a13, 0x029a0a33, 0x01ca0a33, 0x00da3023, 0x00ea3423, 0x00fa3823,
   0x00148493, 0x0164ba13]
def copyCode : List (BitVec 32) :=
  [0x1c8e3a03, 0x0141b023, 0x1d0e3a03, 0x0141b423, 0x1d8e3a03, 0x0141b823,
   0x1e0e3a03, 0x0141bc23, 0x1e8e3a03, 0x0341b023, 0x1f0e3a03, 0x0341b423,
   0x1f8e3a03, 0x0341b823, 0x200e3a03, 0x0341bc23, 0x208e3a03, 0x0541b023,
   0x04818193, 0x00120213, 0x001d8d93]

def tailCode (m : Mode) := headerCode ++ [0x00000073] ++ replyCode ++
  [if m = .sign then 0xebdff06f else 0xed1ff06f] ++ endCode ++
  [if m = .sign then 0xe20a14e3 else 0xe20a1ee3] ++ copyCode ++
  [if m = .sign then 0xda7de4e3 else 0xdc7deee3, 0x19c23a13,
   if m = .sign then 0xcc0a12e3 else 0xce0a1ce3, 0x00008067]

theorem start_at : CodeAt Keygen.Image2752.image 6204 startCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem init_at : CodeAt Signer.image 24316 initCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem keep_at : CodeAt Signer.image 24468 keepCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem test_at (m : Mode) : CodeAt m.image m.test testCode := by
  cases m <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem tail_at (m : Mode) : CodeAt m.image m.header (tailCode m) := by
  cases m <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev start.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r9 := (.c 0#64), r28 := (.c 0x6000#64) }, [], []⟩, (.c 0x1844#64), .fuel, 2, 2⟩
theorem start : (symRun {} startCode 6204 2) = some start.res := by rfl
abbrev init.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .mul (.c 0x3b1#64) (.reg .x4))
  ⟨⟨{ RegFile.init with r6 := (.bin .add (.bin .sll e0 (.c 2#64)) (.c 0xe40000#64)), r9 := (.c 0#64), r20 := (.c 0xe40000#64), r24 := (.bin .add (.bin .sll e0 (.c 4#64)) (.c 0x830000#64)), r28 := (.c 0x6000#64) }, [], []⟩, (.c 0x5f24#64), .fuel, 10, 13⟩
theorem init : (symRun {} initCode 24316 10) = some init.res := by rfl
abbrev storeLo.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [(⟨(some (.reg .x24)), 8#64⟩, (.reg .x14)), (⟨(some (.reg .x24)), 0#64⟩, (.reg .x13))], [.valid ⟨(some (.reg .x24)), 8#64⟩ 8, .valid ⟨(some (.reg .x24)), 0#64⟩ 8]⟩, (.c 0x5f9c#64), .fuel, 2, 2⟩
theorem storeLo : (symRun {} loCode 24468 2) = some storeLo.res := by rfl
abbrev inc.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.bin .add (.reg .x6) (.c 4#64)), r24 := (.bin .add (.reg .x24) (.c 16#64)) }, [], []⟩, (.c 0x5fa8#64), .fuel, 2, 2⟩
theorem inc : (symRun {} incCode 24480 2) = some inc.res := by rfl

#print axioms init_at
#print axioms test_at
#print axioms tail_at
end Alias29.U2752.LeafMark
