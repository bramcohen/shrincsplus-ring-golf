import Mathlib.Tactic.Eval
import Alias29ContactsReplay

/-!
Universal packed guard-coverage histograms for cells `(1, 0)`, `(2, 0)`, and `(1, 1)`
over `Short2755.Primary.RootGame.Alias29.FastPairs` (`src/Alias29ContactsReplay.lean`).

* `hist10Block 165 = hist10Pack`: 16-bit limbs at `16 * x` (`0 ≤ x ≤ 4`, total `1020`).
* `histPairBlock 0 165 = histPairPack`: 48-bit stride per `x` (`0 ≤ x ≤ 313`), low 24 bits
  carrying the `(2, 0)` count (total `1,040,400 < 2^24`) and high 24 bits (`+ 24`) carrying
  the `(1, 1)` count (total `6,242,400 < 2^24`), verified in 11 sixteen-row kernel batches.
-/
set_option autoImplicit false
set_option Elab.async false

namespace Short2755.Primary.RootGame.Alias29.FastPairs
set_option maxRecDepth 50000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 10000000

def atom10 (t : Nat) : Nat := 1 <<< (16 * t)
def atom20 (t : Nat) : Nat := 1 <<< (48 * t)
def atom11 (t : Nat) : Nat := 1 <<< (48 * t + 24)

def hist10Term (i : Nat) : Nat :=
  let w := multiplicity i
  if w = 0 then 0 else (4 * w) * atom10 (g0 (aa i) (bb i) (cc i) (aa i) (bb i) (cc i))

def hist10Block : Nat → Nat
  | 0 => 0
  | i + 1 => hist10Term i + hist10Block i

def histCombine (a b c d e f : Nat) : Nat :=
  (4 * atom20 (g0 a b c d e f) + 4 * atom20 (g1 a b c d e f) + 8 * atom20 (g2 a b c d e f)) +
  (40 * atom11 (g3 a b c d e f) + 8 * atom11 (g4 a b c d e f) + 8 * atom11 (g5 a b c d e f) +
   8 * atom11 (g6 a b c d e f) + 8 * atom11 (g7 a b c d e f) + 4 * atom11 (g8 a b c d e f) +
   4 * atom11 (g9 a b c d e f) + 8 * atom11 (g10 a b c d e f) + 8 * atom11 (g2 a b c d e f))

def histPairTerm (i j : Nat) : Nat :=
  let w := multiplicity i * multiplicity j
  if w = 0 then 0 else w * histCombine (aa i) (bb i) (cc i) (aa j) (bb j) (cc j)

def histPairRow (i : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => histPairTerm i j + histPairRow i j

def histPairBlock (lo : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => histPairRow (lo + n) 165 + histPairBlock lo n

def hist10Pack : Nat := 0x100138027400400000

theorem hist10_eq : hist10Block 165 = hist10Pack := by decide +kernel

def histBatchVal0 : Nat := eval% (histPairBlock 0 16)
def histBatchVal16 : Nat := eval% (histPairBlock 16 16)
def histBatchVal32 : Nat := eval% (histPairBlock 32 16)
def histBatchVal48 : Nat := eval% (histPairBlock 48 16)
def histBatchVal64 : Nat := eval% (histPairBlock 64 16)
def histBatchVal80 : Nat := eval% (histPairBlock 80 16)
def histBatchVal96 : Nat := eval% (histPairBlock 96 16)
def histBatchVal112 : Nat := eval% (histPairBlock 112 16)
def histBatchVal128 : Nat := eval% (histPairBlock 128 16)
def histBatchVal144 : Nat := eval% (histPairBlock 144 16)
def histBatchVal160 : Nat := eval% (histPairBlock 160 5)
def histPairPack : Nat := 0x3000002000000000000000000000000000003000002000004800003000000000000000000000000000004800003000000000000000000000000000006c00004800000000000000000000000000009c0000680000000000000000000000000000900000600000480000300000000000000000900000600000d800009000000000000000009000006000006c0000480000000000000000600000400001740000f80000000000000000c000008000009000006000004800003000009c0000680001b000012000000000000000009c0000680002880001b000006c0000480000c00000800001b00001200000900000600000900000600001200000c00000000000000000d800009000036c0002480000900000600000000000000006fc0004a80000a80000700001440000d80001440000d800022800017000009000006000000000000000006c0000480001f80001500004380002d00002880001b00003240002180004800003000003180002100004200002c00000600000400001200000c00000000000000001680000f00003f00002a00001800001000002700001a00003f00002a000066c0004480004ec0003480003d80002900001680000f00002dc0001e80004200002c00001200000c00000d80000900004440002d80003540002380003180002100004200002c000069c00046800033000022000069c0004680001200000c00006b40004780004680002f00006780004500000000000000004d40003380003f000029c00057c0003a80002580001900001200000c00008b80005d00007380004d00006300004200006840004580005a00003c00009000006000004380002d00002040001580004800003000001440000d80009b400067000045c0002e800063000042000048c000308000ea00009c00004740002f80007b00005200002d00001e0000b1c0007680002d00001e00004f80003500006840004580006fc00049800096c0006380008b80005cc000390000260000324000218000da40009180004200002c000099c000668000b040007580002a00001c0000a080006b00007d400053800033000021c000f60000a100003000002000009b40006500005dc0003e8000978000650000384000258001344000cd800060000040000081000056000048c000308000b700007a0000a500006d80002e80001f0000f180009a8000a500006e000095400062800092400060000099c0006440009180006100009600006400009fc0006a8000548000390000aec000738000aac0007040007c8000530000f280009e8000c6c000808000eac0009c00008fc0006080010a4000a7400033800024000085c0005980007200004a8000e44000998000c040008180007140004d0000de8000970000fc0000a2c000d04000888000d540008f8001754000ed80006ac0004340008840005f8000a4c0006c80004500003200011f4000c4c000c2c0008100010e4000b60000d08000900000af80007ac0012c0000c400015c8000e08000dec0008e0000bd8000830001024000a68000d54000938000cd400092800070c0005840011d4000c38001338000cd8000b6c0007e8001c5c001220000f84000b180013dc000c24001248000cf8000ef0000ab0000c78000870001bb80011400009880007e0000f20000b70001504000e68000b0c0007cc0020940014100017b4000fc40015b4000d88001d20001294001230000d70001338000de8001138000cb8000e6c000a98001b080011b80017100010480013a0000ea0001b740012000022b40014700020e8001114001f3c0013e0001b980014d800134c001028001d48001260001748001078001a600012d0002ad8001a8800189c0011ec002044001500001bb80013f00022c40018000022000016f0002b54001ac8002e48001d0400287c001378002a240019b8002e98001e10001f6000179000204800172800381c00212c001bbc0016700022780018e0002e4c001fd0002b3c001ea4002d68001cc800416400276c0034c4001998002da8001d2000394c0022c0002b40001d7800247c001a70003e48002238002768001d300036680021d00045bc001f28003058001f700041c8002960004b200022840037840020c000372c00220c003d4c002180002e40001f780037e8001f600056440026a0003cf80027280033e0002050003a70002308004e50002ca80041080020500049d00024c4003988002408004240002170005bc0002898004a9000284c003468001e88005c040026d8005b58003040003b84002338006f88002e70004fa0002558005ae0002210006b080028e40033e00021d80049ec0021380050f8002ae00054c80028e0003b00001ec80090000034fc008b90002cf0004624002314006f64002ac80046e4002614003c84001df80089b4002ccc003d70001b6000a8c00023e0005bfc0023d8009c6c00324000808c0027a80093b80028d8004fc8002230005e94001bd800a25c0022900078fc001e50004d6c0018c800ff900032080065cc001858005e480013c800c40c0021a0004f340012440071740014100154ac002144005898000c18011fa80009cc12b12000075025d5840007140406c4000040000000000000

private theorem histBatch0 : histPairBlock 0 16 = histBatchVal0 := by decide +kernel
private theorem histBatch16 : histPairBlock 16 16 = histBatchVal16 := by decide +kernel
private theorem histBatch32 : histPairBlock 32 16 = histBatchVal32 := by decide +kernel
private theorem histBatch48 : histPairBlock 48 16 = histBatchVal48 := by decide +kernel
private theorem histBatch64 : histPairBlock 64 16 = histBatchVal64 := by decide +kernel
private theorem histBatch80 : histPairBlock 80 16 = histBatchVal80 := by decide +kernel
private theorem histBatch96 : histPairBlock 96 16 = histBatchVal96 := by decide +kernel
private theorem histBatch112 : histPairBlock 112 16 = histBatchVal112 := by decide +kernel
private theorem histBatch128 : histPairBlock 128 16 = histBatchVal128 := by decide +kernel
private theorem histBatch144 : histPairBlock 144 16 = histBatchVal144 := by decide +kernel
private theorem histBatch160 : histPairBlock 160 5 = histBatchVal160 := by decide +kernel

theorem splitHistPairBlock (lo i n : Nat) :
    histPairBlock lo (i + n) = histPairBlock (lo + i) n + histPairBlock lo i := by
  induction n with
  | zero => simp [histPairBlock]
  | succ n ih =>
    change histPairRow (lo + (i + n)) 165 + histPairBlock lo (i + n) =
      histPairRow (lo + i + n) 165 + histPairBlock (lo + i) n + histPairBlock lo i
    rw [ih, Nat.add_assoc lo i n, Nat.add_assoc]

private theorem histBatchSum_eq :
    histBatchVal160 + (histBatchVal144 + (histBatchVal128 + (histBatchVal112 +
    (histBatchVal96 + (histBatchVal80 + (histBatchVal64 + (histBatchVal48 +
    (histBatchVal32 + (histBatchVal16 + histBatchVal0))))))))) = histPairPack := by
  decide +kernel

theorem histPair_eq : histPairBlock 0 165 = histPairPack := by
  rw [splitHistPairBlock 0 160 5, Nat.zero_add, histBatch160]
  rw [splitHistPairBlock 0 144 16, Nat.zero_add, histBatch144]
  rw [splitHistPairBlock 0 128 16, Nat.zero_add, histBatch128]
  rw [splitHistPairBlock 0 112 16, Nat.zero_add, histBatch112]
  rw [splitHistPairBlock 0 96 16, Nat.zero_add, histBatch96]
  rw [splitHistPairBlock 0 80 16, Nat.zero_add, histBatch80]
  rw [splitHistPairBlock 0 64 16, Nat.zero_add, histBatch64]
  rw [splitHistPairBlock 0 48 16, Nat.zero_add, histBatch48]
  rw [splitHistPairBlock 0 32 16, Nat.zero_add, histBatch32]
  rw [splitHistPairBlock 0 16 16, Nat.zero_add, histBatch16]
  rw [histBatch0, histBatchSum_eq]

def hist10Count (x : Nat) : Nat := (hist10Pack >>> (16 * x)) % 65536
def hist20Count (x : Nat) : Nat := (histPairPack >>> (48 * x)) % 16777216
def hist11Count (x : Nat) : Nat := (histPairPack >>> (48 * x + 24)) % 16777216

#print axioms hist10_eq
#print axioms splitHistPairBlock
#print axioms histPair_eq
end Short2755.Primary.RootGame.Alias29.FastPairs
