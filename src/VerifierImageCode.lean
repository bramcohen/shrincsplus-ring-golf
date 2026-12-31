import Alias29Images
import SaltReader
import VerifyDigestSteps
import Alias29DigestGateInit
namespace Alias29.U2752.Verifier
open ShrincsGolf ShrincsGolf.Riscv
set_option autoImplicit false
abbrev Ins := BitVec 32
abbrev Code := List Ins
def reg (op d f a b : Nat) : Ins := .ofNat 32 (op + 128*d + 4096*f + 32768*a + 1048576*b)
def imm (d f a : Nat) (n : Int) := reg 19 d f a (n % 4096).toNat
def addi (d a : Nat) (n : Int) := imm d 0 a n
def mv (d a : Nat) := addi d a 0
def andi (d a n : Nat) := imm d 7 a n
def shl (d a n : Nat) := imm d 1 a n
def shr (d a n : Nat) := imm d 5 a n
def add (d a b : Nat) := reg 51 d 0 a b
def sub (d a b : Nat) := reg 51 d 0 a (b+1024)
def bor (d a b : Nat) := reg 51 d 6 a b
def band (d a b : Nat) := reg 51 d 7 a b
def lsl (d a b : Nat) := reg 51 d 1 a b
def lsr (d a b : Nat) := reg 51 d 5 a b
def ltu (d a b : Nat) := reg 51 d 3 a b
def mul (d a b : Nat) := reg 51 d 0 a (b+32)
def mulhu (d a b : Nat) := reg 51 d 3 a (b+32)
def divu (d a b : Nat) := reg 51 d 5 a (b+32)
def remu (d a b : Nat) := reg 51 d 7 a (b+32)
def lui (d addr : Nat) : Ins := .ofNat 32 (55 + 128*d + ((addr+2048)/4096)*4096)
def li (d n : Nat) : Code :=
 if n < 2048 then [addi d 0 n] else [lui d n, addi d d (Int.ofNat ((n+2048)%4096) - 2048)]
def ld (d a : Nat) (n : Int) := reg 3 d 3 a (n % 4096).toNat
def store (f b a : Nat) (n : Int) :=
 let v := (n % 4096).toNat
 reg 35 (v % 32) f a (b + v/32*32)
def sd := store 3
def branch (f a b : Nat) (words : Int) : Ins :=
 let v := (4*words % 8192).toNat
 reg 99 (v/2%16*2 + v/2048%2) f a (b+32*(v/32%64+v/4096*64))
def jump (words : Nat) : Ins :=
 let v := words * 4
 .ofNat 32 (111 + v/4096*4096 + v/2048%2*2^20 + v/2%1024*2^21)
def skip (f a b : Nat) (body : Code) : Code := branch f a b (body.length+1) :: body
def choose (f a b : Nat) (yes no : Code) : Code :=
 skip f a b (no ++ [jump (yes.length+1)]) ++ yes
def repeatWhile (f a b : Nat) (body : Code) : Code :=
 body ++ [branch f a b (-(body.length : Int))]
def reject : Code := [addi 5 0 1, addi 10 0 1, 0x73]
def legacy (lo hi : Nat) : Code :=
 (Images.Verify.code.drop ((lo-4096)/4)).take ((hi-lo)/4)
def base := 0xfe6000
def rows := base + 0x2700
def descriptors := base + 0x2b40
def paths := descriptors + 143*32
def entry : Code :=
 SaltReader.code 0 64 64 28 ++ VerifyDigest.code ++ DigestGate.block ++
 skip 1 16 0 reject ++ [lui 5 4096, sd 17 5 288]
def box (offset width mass x y profile : Nat) : Code :=
 li 8 offset ++ [sub 9 9 8, addi 8 0 mass, divu 9 9 8, addi 8 0 width,
  remu 16 9 8, divu 12 9 8, addi 16 16 x, addi 12 12 y, addi 8 0 profile, sd 8 5 296]
def position : Code :=
 [shr 13 6 9, andi 13 13 511, addi 8 0 29, remu 9 15 8] ++
 li 8 2160 ++ [mul 9 9 8, addi 8 0 39, divu 10 7 8, remu 7 7 8,
  addi 8 0 135, remu 10 10 8, shl 10 10 4, add 9 9 10, shr 10 6 25, andi 10 10 15,
  add 9 9 10] ++ li 8 4992 ++ [mul 9 9 8, shl 7 7 7, add 9 9 7, shr 6 6 18,
  andi 6 6 127, add 9 9 6] ++ li 8 223142400 ++
 choose 6 9 8 (box 0 960 745 0 0 0) (li 8 231329280 ++
  choose 6 9 8 (box 223142400 32 820 960 0 1) (li 8 310049280 ++
   choose 6 9 8 (box 231329280 960 820 0 312 2) (box 310049280 32 828 960 312 3)))
def ringDigits : Code :=
 legacy 0x1538 0x15ec ++ [lui 17 base] ++ legacy 0x15f0 0x1678 ++
 [lui 17 (base+8192)] ++ legacy 0x167c 0x16bc ++
 li 6 (base+0x2200) ++ [ld 6 6 0] ++ legacy 0x16c8 0x16f8 ++
 [lui 17 base] ++ legacy 0x16fc 0x18d4 ++ [lui 17 (base+4096)] ++ legacy 0x18d8 0x19a0
def copyHigh : Code :=
 li 5 2629 ++ li 7 2832 ++ li 31 0x6000 ++ [mv 6 31, addi 11 31 200] ++
 repeatWhile 6 5 7 [reg 3 8 4 5 0, store 0 8 6 0, addi 5 5 1, addi 6 6 1] ++
 [store 0 0 6 0]
def divide : Code :=
 [ld 15 12 0, mv 16 11, mv 17 0, mv 26 0] ++
 repeatWhile 7 16 31 [reg 3 18 6 16 0, shl 17 17 32, bor 17 17 18, divu 18 17 15,
  remu 17 17 15, store 2 18 16 0, bor 26 26 18, addi 16 16 (-4)] ++
 [reg 3 18 6 11 0] ++ skip 1 18 0 (skip 0 11 31 [addi 11 11 (-4)])
def extract : Code :=
 [ld 19 12 8, ld 21 12 16, ld 22 12 24, andi 20 19 63, shr 19 19 6,
  shl 19 19 3, addi 19 19 80, ld 23 19 0, ld 24 19 8] ++
 skip 0 20 0 [sub 6 0 20, ld 7 19 16, lsr 23 23 20, lsl 8 24 6, bor 23 23 8,
  lsr 24 24 20, lsl 7 7 6, bor 24 24 7]
def combine : Code :=
 [addi 5 0 64] ++
 choose 6 21 5
  (choose 0 21 0 [mv 23 17, mv 24 0, mv 25 0]
    [shl 23 23 2, shr 23 23 2, shl 6 17 62, bor 23 23 6, shr 24 17 2, mv 25 0])
  [addi 6 0 128, sub 6 6 21, lsl 24 24 6, lsr 24 24 6, sub 7 21 5,
   lsl 7 17 7, bor 24 24 7, lsr 25 17 6] ++
 [sd 23 13 0, sd 24 13 8, sd 25 13 16, sd 22 13 24, addi 12 12 32, addi 13 13 32]
def expand : Code := repeatWhile 6 13 14 (divide ++ extract ++ combine)
def unpack : Code :=
 copyHigh ++ li 12 descriptors ++ li 13 0x2000 ++ li 14 (0x2000+143*32) ++ expand ++
 [lui 5 4096, ld 5 5 296, addi 6 0 1152, mul 5 5 6, add 12 12 5] ++
 li 13 0x5000 ++ [addi 14 13 1152] ++ expand ++ skip 0 26 0 reject
end Alias29.U2752.Verifier
