import VerifierImageData
import PathMergeCode
import KeygenRootPackets
import RootPackSteps
import KeyExitSteps
namespace Alias29.U2752.Verifier
set_option autoImplicit false
def forward : Code :=
 legacy 0x1f44 0x1f84 ++ li 24 (base+8470) ++ legacy 0x1f8c 0x2034
def ringPair : Code :=
 legacy 0x2038 0x2058 ++ [addi 6 0 1, mv 7 28] ++
 skip 1 9 6 [bor 7 7 30] ++ [sd 7 10 8] ++ legacy 0x205c 0x20d4
def merge : Code := PathMerge.prepare ++ [0x73] ++ PathMerge.reduce
def ring : Code :=
 li 30 0x3120 ++ [ld 30 30 0, shl 30 30 32] ++ forward ++
 [jump (1 + ringPair.length)] ++
 repeatWhile 5 9 0 (ringPair ++ legacy 0x20d4 0x221c) ++
 legacy 0x2220 0x2234 ++ [addi 10 0 1280] ++ legacy 0x2244 0x225c ++ merge
def expandSibling : Code :=
 [mulhu 5 7 9, mul 7 7 9, mul 8 8 9, add 8 8 5, add 6 7 6,
  ltu 5 6 7, add 7 8 5]
def splitPath : Code :=
 [addi 11 0 131, remu 10 8 11, divu 8 8 11,
  shl 10 10 32, shr 12 7 32, bor 10 10 12, divu 12 10 11, remu 10 10 11,
  shl 10 10 32, shl 7 7 32, shr 7 7 32, bor 10 10 7, divu 7 10 11,
  remu 10 10 11, shl 12 12 32, bor 7 7 12]
def sibling : Code :=
 [ld 9 24 24, ld 7 24 0, ld 8 24 8, addi 24 24 32,
  addi 5 9 (-1), band 6 5 9] ++
 choose 0 6 0 ([band 6 20 5] ++ expandSibling)
  (splitPath ++
    [addi 5 0 1, shl 5 5 32, remu 5 5 9, mul 5 5 5,
     shl 6 21 8, shr 6 6 8, remu 6 6 9, mul 6 6 5, remu 5 20 9,
     add 6 6 5, remu 6 6 9] ++ expandSibling ++
    [shr 5 7 56] ++ skip 0 5 0 reject ++ [shl 10 10 56, bor 7 7 10])
def orderPair : Code :=
 [andi 5 22 1, mv 14 0, mv 17 0] ++
 choose 0 5 0 [mv 12 20, mv 13 21, mv 15 6, mv 16 7]
  [mv 12 6, mv 13 7, mv 15 20, mv 16 21]
def parent : Code :=
 orderPair ++ [shr 22 22 1, shl 5 22 16, bor 10 26 5, shl 5 28 28,
  bor 10 10 5, mv 11 27] ++ merge ++ [mv 20 10, mv 21 11, addi 28 28 1]
def climb := repeatWhile 6 28 25 (sibling ++ parent)
def owner : Code :=
 [mv 20 10, mv 21 11, lui 5 4096, ld 22 5 272, ld 25 5 280, addi 25 25 (-1),
  addi 26 0 1536, ld 27 5 224, mv 28 0] ++ li 24 0x5000 ++ climb ++ sibling ++ orderPair
def top : Code :=
 [lui 5 4096, ld 6 5 288] ++ li 5 0x3140 ++ [ld 7 5 0, ld 8 5 8] ++
 li 9 75723 ++ expandSibling ++ [mv 18 6, mv 19 7] ++
 legacy 0x2c4c 0x2c88 ++
 [shr 6 10 19, mv 7 18, mv 8 19, addi 9 0 5] ++ expandSibling ++
 [shl 7 7 19, shr 8 6 45, bor 7 7 8, shl 6 6 19,
  shr 5 7 56, addi 8 0 131] ++ skip 6 5 8 reject ++
 [shl 5 20 45, shr 5 5 45, bor 6 6 5] ++ orderPair
def compareKey : Code := Keygen.RootPackets.code ++ RootPack.code ++ KeyExit.code
end Alias29.U2752.Verifier
