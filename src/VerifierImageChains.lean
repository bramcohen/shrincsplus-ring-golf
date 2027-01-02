import VerifierImageData
import PathMergeCode
import KeygenRootPackets
import RootPackSteps
import KeyExitSteps
import ChainDigitCode
import FoldRoundCursor
import PairWriteCode
import DrawArithmeticCode
import VerificationLeafCode
namespace Alias29.U2752.Verifier
section
set_option autoImplicit false

/-- x8 advances over the 46 row records, then backs up to row 45.
The sibling marks occupy records 2..47. The first record supplies
the distinct radix-135 initial mark. -/
def forward : Code :=
  legacy 0x1f44 0x1f84 ++ li 24 (base+8470) ++ legacy 0x1f8c 0x2034

/-- Build the degree-seven pair packet at row 1 with the nonce in
the serial's upper half. Keep x28 unchanged for subsequent unary
calls. All other pair serials have zero in the nonce field. -/
def ringPair : Code :=
  legacy 0x2038 0x2058 ++ [addi 6 0 1, mv 7 28] ++
  skip 1 9 6 [bor 7 7 30] ++ [sd 7 10 8] ++ legacy 0x205c 0x20d4

def merge : Code := PathMerge.prepare ++ [0x73] ++ PathMerge.reduce

/-- Start at the guard chain, not a pair. The conditional branch on
the last instruction of the inherited loop is relocated to ringPair.
The owner root opening uses kind 5 and the two final ordered labels. -/
def ring : Code :=
  li 30 0x3120 ++ [ld 30 30 0, shl 30 30 32] ++ forward ++
  [jump (1 + ringPair.length)] ++
  repeatWhile 5 9 0 (ringPair ++ legacy 0x20d4 0x221c) ++
  legacy 0x2220 0x2234 ++ [addi 10 0 1280] ++ legacy 0x2244 0x225c ++ merge

/-- x7:x6 = (x8:x7)*x9 + x6 with a single-word addend.
Inputs for the paths have products below 2^128 even for a padded
last quotient. The checks below enforce the smaller node radix. -/
def expandSibling : Code :=
  [mulhu 5 7 9, mul 7 7 9, mul 8 8 9, add 8 8 5, add 6 7 6,
   ltu 5 6 7, add 7 8 5]

/-- Split a non-power-of-two wire quotient into floor(low120/m)
and the independent high digit. Divide the high limb first, then
the upper and lower 32-bit halves of the low limb, carrying < 131. -/
def splitPath : Code :=
  [addi 11 0 131, remu 10 8 11, divu 8 8 11,
   shl 10 10 32, shr 12 7 32, bor 10 10 12, divu 12 10 11, remu 10 10 11,
   shl 10 10 32, shl 7 7 32, shr 7 7 32, bor 10 10 7, divu 7 10 11,
   remu 10 10 11, shl 12 12 32, bor 7 7 12]

/-- Current node in x21:x20. JoinLabelWords matches only the low
120 bits, independent of the radix-131 digit. On powers of two the
quotient is the whole sibling divided by m. Otherwise compute the
matched residue using 2^64 = (2^32)^2 modulo m (m ≤ 512), combine
the low quotient and residue, check for overflow, then insert the
separate digit. Advance the path pointer even on the last edge. -/
def sibling : Code :=
  [ld 9 24 24, ld 7 24 0, ld 8 24 8, addi 24 24 32,
   addi 5 9 (-1), band 6 5 9] ++
  choose 0 6 0 ([band 6 20 5] ++ expandSibling)
    (splitPath ++
      [addi 5 0 1, shl 5 5 32, remu 5 5 9, mul 5 5 5,
       shl 6 21 8, shr 6 6 8, remu 6 6 9, mul 6 6 5, remu 5 20 9,
       add 6 6 5, remu 6 6 9] ++ expandSibling ++
      [shr 5 7 56] ++ skip 0 5 0 reject ++ [shl 10 10 56, bor 7 7 10])

/-- Low bit of x22 picks the order. No Merkle node has a 129th bit. -/
def orderPair : Code :=
  [andi 5 22 1, mv 14 0, mv 17 0] ++
  choose 0 5 0 [mv 12 20, mv 13 21, mv 15 6, mv 16 7]
    [mv 12 6, mv 13 7, mv 15 20, mv 16 21]

/-- x26 holds kind and layer, x27 tree address, x28 height and x25
exclusive height bound. The result of each merge becomes the current node. -/
def parent : Code :=
  orderPair ++ [shr 22 22 1, shl 5 22 16, bor 10 26 5, shl 5 28 28,
    bor 10 10 5, mv 11 27] ++ merge ++ [mv 20 10, mv 21 11, addi 28 28 1]

def climb := repeatWhile 6 28 25 (sibling ++ parent)

/-- The last sibling is consumed by the next layer's draw. -/
def owner : Code :=
  [mv 20 10, mv 21 11, lui 5 4096, ld 22 5 272, ld 25 5 280, addi 25 25 (-1),
   addi 26 0 1536, ld 27 5 224, mv 28 0] ++ li 24 0x5000 ++ climb ++ sibling ++ orderPair

/-- For the last pair the public-key residue fixes the missing base-5
digit. The message token fixes the next digit. Recombine the top
quotient Q as ((Q*75723+token)*5+residue)*2^19 + current%2^19.
The old block 0x2c4c..0x2c88 computes residue*2^19 in x10. -/
def top : Code :=
  [lui 5 4096, ld 6 5 288] ++ li 5 0x3140 ++ [ld 7 5 0, ld 8 5 8] ++
  li 9 75723 ++ expandSibling ++ [mv 18 6, mv 19 7] ++
  legacy 0x2c4c 0x2c88 ++
  [shr 6 10 19, mv 7 18, mv 8 19, addi 9 0 5] ++ expandSibling ++
  [shl 7 7 19, shr 8 6 45, bor 7 7 8, shl 6 6 19,
   shr 5 7 56, addi 8 0 131] ++ skip 6 5 8 reject ++
  [shl 5 20 45, shr 5 5 45, bor 6 6 5] ++ orderPair

/-- Key generation and verification use exactly the same three calls
and public key packing. Compare both words before HALT. -/
def compareKey : Code := Keygen.RootPackets.code ++ RootPack.code ++ KeyExit.code
end
section
set_option autoImplicit false

/-- The draw consumes the final pair from the preceding path.
wireHWots has a zero counter and two 128-bit node inputs. -/
def draw : Code :=
  [lui 10 4096, sd 24 10 304, ld 27 10 224, ld 5 4 72, lsr 27 27 5,
   shl 5 23 3, add 5 10 5, ld 26 5 232, shl 5 23 8, shl 6 26 12,
   bor 5 5 6, addi 5 5 4, sd 5 10 0, sd 27 10 8, sd 12 10 16, sd 13 10 24,
   sd 15 10 32, sd 16 10 40, sd 0 10 48, sd 0 10 56,
   mv 5 0, addi 11 0 64, addi 12 10 64, 0x73,
   ld 13 4 0, ld 14 4 8, ld 30 4 16] ++ DrawArithmetic.code ++
  [ld 7 4 24] ++ skip 6 29 7 reject ++ SplitDecoder.code

/-- The division leaves q in x29. Recover the leaf sibling using
the sibling-remainder convention. Reject the incomplete last group.
The covering test uses the last nine digits. It does not enforce
the signer's additional constraint on the number of zero starts. -/
def check : Code :=
  [ld 9 4 32, remu 6 29 9, shl 5 23 5, lui 7 0x3000, add 5 5 7,
   ld 7 5 352, ld 8 5 360] ++ expandSibling ++
  [ld 8 4 96, lsr 8 7 8, addi 9 0 131] ++ skip 6 8 9 reject ++
  [lui 5 4096, sd 6 5 320, sd 7 5 328,
   ld 3 4 40, shl 11 3 3, lui 5 0x4000, add 11 11 5, addi 10 4 104] ++
  VerifyCoverage.code.take 19 ++ skip 1 12 0 reject

/-- Read one 129-bit signature mark, its decoded digit d and its
address. The first HT3 digit has one fewer step. Start at w-1-d. -/
def mark : Code :=
  [ld 18 4 80, shl 17 25 5, add 18 18 17,
   ld 10 18 0, ld 11 18 8, ld 12 18 16, shl 13 1 12, shl 17 26 16,
   bor 13 13 17, shl 17 25 28, bor 13 13 17, mv 14 27,
   ld 15 4 48, ltu 17 25 30, sub 15 15 17, lui 18 0x4000, shl 17 25 3,
   add 18 18 17, ld 16 18 0, sub 15 15 16]

/-- Insert x12 into the high mask and save the two further limbs.
The addresses agree with PairWrite.src. -/
def save : Code :=
  [lui 5 4096, shl 6 25 4, add 5 5 6, sd 10 5 1552, sd 11 5 1560,
   lsl 6 12 25, bor 24 24 6, addi 25 25 1]

/-- x1 saves the layer across writes, x3 bounds the next group,
x9 advances through the nine selector row addresses. x20 and x21
are the pair writer's cursors and survive all absorbing rounds. -/
def plain : Code :=
  [mv 1 23, mv 25 0, mv 24 0, addi 9 4 192] ++
  repeatWhile 6 25 3 ([ld 30 4 56] ++ mark ++ ChainDigit.code.take 39 ++ save)

def absorb (count : Nat) : Code :=
  [addi 3 3 count] ++ repeatWhile 6 25 3
    ([mv 30 0] ++ mark ++ ChainDigit.setup ++ [ld 8 9 0, addi 9 9 8] ++
     FoldRound.Cursor.init ++ PairSelector.Half.code (FoldRound.body (some 0)) ++
     ChainDigit.finish ++ save)

/-- Six pairs and, on the odd rows, a zero-padded seventh.
Only the completed tiers are supplied to later chains. -/
def chains : Code :=
  plain ++ PairWrite.setup ++ (List.replicate 6 PairWrite.full).flatten ++
  [andi 5 3 1] ++ skip 0 5 0 PairWrite.padded ++
  absorb 4 ++ [addi 5 3 (-4), lsr 22 24 5] ++ PairWrite.full ++ PairWrite.full ++
  absorb 2 ++ [addi 5 3 (-2), lsr 22 24 5] ++ PairWrite.full ++ absorb 3

/-- The leaf nonce is the step field (bits 33..39), held across
the repeat. The double-call selector removes only the high mask.
x20 points at the last three endpoints after the last pair write. -/
def leaf : Code :=
  [mv 23 1, mv 8 1, shl 5 23 5, lui 6 0x3000, add 5 5 6, ld 5 5 160,
   shl 5 5 33, shl 6 23 12, bor 5 5 6, shl 6 26 16, bor 5 5 6, addi 5 5 256,
   addi 6 25 (-3), lsr 6 24 6, shl 6 6 40, bor 5 5 6,
   lui 10 4096, sd 5 10 0, sd 27 10 8] ++
  (List.range 6).flatMap (fun j => [ld 5 20 (8*j : Nat), sd 5 10 (16+8*j : Nat)]) ++
  [mv 5 0, addi 11 0 64, addi 12 10 16] ++ LeafDispatch.code ++
  [ld 20 12 0, ld 21 12 8, ld 6 12 16, addi 7 0 131, remu 6 6 7, ld 7 4 96,
   sub 8 0 7, lsl 21 21 8, lsr 21 21 8, lsl 6 6 7, bor 21 21 6]

/-- Deep paths start at depth zero and the leaf index. The other
two cases start at depth one and skip one position per preceding pair. -/
def tree : Code :=
  [lui 5 4096, ld 24 5 304, ld 6 5 320, ld 7 5 328, ld 8 4 64,
   mv 22 26, mv 28 0] ++
  skip 6 26 8 [shr 8 8 1, sub 22 26 8, addi 28 0 1] ++
  [ld 25 4 88, shl 26 23 12, addi 26 26 512] ++
  parent ++ climb

/-- The fourth layer consumes seven path quotients on a long
branch, six on a short one. Its last join is the public-key block.
Other layers hand their final two children to the next draw. -/
def layers : Code :=
  li 4 rows ++ [mv 23 0] ++
  repeatWhile 6 23 3 (draw ++ check ++ chains ++ leaf ++ tree ++
    [addi 3 0 3] ++ skip 0 23 3 (sibling ++ orderPair) ++
    [addi 4 4 272, addi 23 23 1, addi 3 0 4])
end
end Alias29.U2752.Verifier
