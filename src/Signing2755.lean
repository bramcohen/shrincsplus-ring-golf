import Fraction
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
-- Numerical lemmas adapted from #850 Match/Next60Num.lean.
namespace Signing2755
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 500000
open ShrincsGolfCandidate.S2795.FracCodec
def coef (w L V : Nat) : Nat := ((2^(160*w) - 1) / (2^160 - 1)) ^ L / 2^(160*V) % 2^160
def slot : Nat → Nat | 0 => 25 | 1 => 30 | _ => 36
def ZR : ℚ := 1 + 29613885/10^13
def BUDGET_SIGN : Nat := 3744996
def A : Nat := 130
def T_MSG : Nat := 108098
def K_MSG : Nat := 4002
def N : Nat → Nat | 0 => 512 | 1 => 992 | 2 => 512 | _ => 412
def deep : Nat → Nat | 0 => 512 | 1 => 960 | 2 => 512 | _ => 312
def L : Nat → Nat | 0 => 21 | 1 => 22 | 2 => 21 | _ => 22
def w : Nat → Nat | 0 => 54 | 1 => 43 | 2 => 54 | _ => 43
def B : Nat → Nat | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34
def ER : Nat → Nat | 0 => 33 | 1 => 38 | _ => 44
def O1 : Nat := 39
def O3 : Nat := 135
def RAW : Nat := 81
def W1 : Nat := 50
def W2 : Nat := 62
def W3 : Nat := 63
def V : Nat → Nat | 0 => 441 | 1 => 397 | 2 => 441 | _ => 397
def NX : Nat → Nat | 0 => 3678325644537860167151244618087285 | 1 => 3194032312224213006130468879363600 | 2 => 3678325644537860167151244618087285 | _ => 3194032312224213006130468879363600
def NS : Nat → Nat | 0 => 3651275060837418759234603033940030 | 1 => 3149627373765904546993620726510918 | 2 => 3651275060837418759234603033940030 | _ => 3149627373765904546993620726510918
def CT : Nat → Nat | 0 => 46977 | 1 => 54100 | 2 => 46977 | _ => 54100
def CR : Nat → Nat | 0 => 623268 | 1 => 874651 | 2 => 918500 | _ => 1292963
def q : Nat → Nat | 0 => 73541 | 1 => 139025 | 2 => 73541 | _ => 139025
def SrN : Nat → Nat | 0 => 11629939772 | 1 => 11939904331 | 2 => 11629939772 | _ => 11939904331
def mF : Nat := CR 0 + 100
def mT (l : Nat) : Nat := CR (l+1) + 100
theorem counts : ∀ l < 4, coef (w l) (L l) (V l) = NX l := by decide +kernel
/-- Number of folded pairs (`foldM`). -/
def fM (l : Nat) : Nat := (L l - 3 + 1) / 2
/-- Failing 3-chain digit triples for staggered offsets 0, 3, 6 mod `m`. -/
def foldBad (m d0 d1 d2 : Nat) : Bool :=
  !((3 ≤ d0 || m - 3 ≤ d2 || m ≤ d1) && (3 ≤ d1 || 6 ≤ d0 || m ≤ d2) && (m - 6 ≤ d2 || m - 3 ≤ d1 || m ≤ d0))
def badCnt (m a : Nat) : Nat :=
  ((List.range m).map fun d0 => ((List.range m).map fun d1 =>
    if d0 + d1 ≤ a ∧ a - d0 - d1 < m ∧ foldBad m d0 d1 (a - d0 - d1) = true then 1 else 0).sum).sum
/-- Words of 3 failing absorbing digits and `n` digits below `w` with digit sum `v`. -/
def coef2 (m w n v : Nat) : Nat :=
  (((List.range (3 * m)).map fun a => badCnt m a * 2^(160*a)).sum * ((2^(160*w) - 1) / (2^160 - 1)) ^ n) / 2^(160*v) % 2^160
theorem rule_counts : ∀ l < 4, fM l < w l - 1 ∧ ((List.range 3).map fun j => (L l - 3).choose j * coef2 (fM l) (w l - 1) (L l - 3 - j) (V l - j*(w l - 1))).sum + NS l =
  ((List.range 3).map fun j => (L l).choose j * coef (w l - 1) (L l - j) (V l - j*(w l - 1))).sum := by decide +kernel
def KH : Nat := 2^24 / A
/-- `Sheet.carries`, `BudVSkip.carry_room`, `RedBillMass.wots_numbers` -/
theorem carries : ∀ l < 4, 0 < CT l * NX l ∧ CT l * NX l ≤ A * 2^120 ∧ A * 2^120 < (CT l + 1) * NX l ∧ KH * CT l * NX l < 2^144 - 1 := by decide +kernel
/-- `UnsentLeak3.dead`: a search fails with chance at least `4^-24`. -/
theorem dead_room : ∀ l < 3, mT l * (KH * NS (l+1)) ≤ 24 * 2^144 := by decide +kernel
/-- **Room for short lists**: 100 more offers take off at least 1/600 of `2^-B`, and the lists fail with at most `2^-10` of it. -/
theorem room : ∀ l < 3, B (l+1) + 10 ≤ ER l ∧ 2^144 ≤ KH * NS (l+1) * 57000 ∧ (56999^100 : Nat) * 600 ≤ 599 * 57000^100 := by decide +kernel
/-- `dead_room` and `room` for the few-time tops and layer 0 (`Unsent0Law`: `dead0`, `fail0`, `count0`). -/
theorem room0 : mF * (KH * NS 0) ≤ 24 * 2^144 ∧ B 0 + 12 ≤ 31 ∧ 2^144 ≤ KH * NS 0 * 57000 ∧ KH * NS 0 * 44900 ≤ 2^144 := by decide +kernel
/-- `Sheet.skips`, `BudFLeaf:79` -/
theorem skips : ∀ l < 4, (NX l - NS l) * 10^7 ≤ q l * NX l ∧ NS l ≤ NX l := by decide +kernel


def Z1 : Nat := 5 * deep 1 + 6 * (N 1 - deep 1)
def Z3 : Nat := 5 * deep 3 + 6 * (N 3 - deep 3)
def Z : Nat := 2^18 * Z1 * Z3
def npos : Nat → Nat
  | 0 => 2^18 * (deep 1 * deep 3)
  | 1 => 2^18 * (deep 1 * (N 3 - deep 3) + (N 1 - deep 1) * deep 3)
  | _ => 2^18 * ((N 1 - deep 1) * (N 3 - deep 3))
/-- The powers of two in `Z1` and `Z3` go to the raw bits. -/
def base : Nat := O1 * O3 * 255*255*255
def Q1 : Nat := 2^W1 / base
def Q2 : Nat := 2^W2 / 255^6
def Q3 : Nat := 2^W3 / 255^6
def acc : ℚ := (2^RAW * base * 255^12 * (Q2 * K_MSG) : Nat) / 2^256

def pL (l : Nat) : ℚ := 1/2^B l + (q l / 10^7)^14
def rad (extra top x y : Nat) :=
  [1,1,1,1,10,9,10,12,422,top,x,y,x,y,8,2^extra,133] ++ List.replicate 168 A
def tail := rad 1 505 91 79
theorem fits : 2^1240 < tail.prod ∧ tail.prod ≤ 2^1248 ∧
    (rad 1 505 91 79).prod ≤ 2^1248 ∧ 2599+156=2755 := by decide +kernel
theorem packed {xs : List Nat} (h : valid tail xs = true) :
    encode tail xs < 2^1248 ∧ decodeChecked tail (encode tail xs) = some xs :=
  ⟨lt_of_lt_of_le (encode_lt h) fits.2.1, decodeChecked_encode h⟩
theorem salt (r : Nat) (h : r < 2^93) :
    r%2^88 + (r/2^88%16)*2^88 + (r/2^92)*2^92 = r ∧ r/2^92 < 2 := by omega
theorem dimensions : K_MSG = Q1*Q3/T_MSG ∧ A*2^120 ≤ 5*2^19*T_MSG*505*2^80 ∧
    (∀ i < 4, A*2^119 ≤ CT i*(if i%2=0 then 91 else 79)*2^104) ∧
    12*512*110 - 16326 - (2049*293+512*7) = 55573 ∧
    2+(40+37+12*34+44)+37+4+(V 0+V 1+V 2+V 3)+4+2 = 2254 ∧
    2254*5024 ≤ 4121*2755 := by decide +kernel
def ws : List (Nat × Nat × Nat × Nat) := [(394675, 1, 44971, 1609043135878), (814646, 3, 31488, 1395196909968), (868204, 3, 46484, 1634998770442), (879039, 3, 49518, 1688315719196), (603641, 2, 37944, 1493792222807), (955770, 4, 5466, 1059515388000), (606391, 2, 38714, 1506007296483), (154, 0, 44, 1000465478114), (718725, 3, 4631, 1050199527836), (1570849, 6, 46613, 1637231052024), (1992642, 8, 33640, 1427316879575), (2011209, 8, 38839, 1507999665299), (1128, 0, 316, 1003347792755), (939, 0, 263, 1002785514638), (1128, 0, 316, 1003347792755), (953597, 4, 4858, 1052723965529)]
def U : List Nat := [20364714069, 20451321918, 20538669509, 20626766362, 20715622161, 20805246758, 20895650174, 20986842608, 21078834436, 21171636217, 21265258698, 21359712815, 21455009700, 21551160686, 21648177308, 21746071311, 21844854654, 21944539512, 22045138286, 22146663604, 22249128328, 22352545559, 22456928634, 22562288797, 22668120587, 22664153924, 1000000]
def ab : List Nat := [11771267709253, 456537, 1248954138551126, 8912261929927, 117523146096]
def X : Nat → Nat | 0 => 31696 | 1 => 35113 | 2 => 34446 | 3 => 12306 | 4 => 17429 | 5 => 18219 | _ => 20798
def HB : Nat → Nat | 0 => 124152 | 1 => 153384 | 2 => 146200 | _ => 95356
def ls : List (List Nat) := [[7668, 1473, 966, 404, 201, 112, 92], [7860, 1495, 979, 411, 206, 116, 72, 63], [9318, 2294, 1193, 450, 216, 120, 99], [7183, 1492, 543, 274, 134, 115, 112], [6477, 1915, 1083, 156, 75]]
def LMAX : Nat := 9318
def H1 : Nat := 133
def PSUB : Nat := 151
def c : ℚ := (2^59 + A : Nat) / (A * 2^179 : Nat)
def PF : Nat := A * 2^121 - PSUB
/-- Guard step 1 is the smallest radix that fits (`Sheet.charges`, `RedBillSite.seed_guard`). -/
theorem guard : (1:ℚ)/(H1*2^121) + 1/2^128 + 1/2^184 ≤ c ∧ ¬ (1:ℚ)/((H1 - 1 : Nat)*2^121) + 1/2^128 + 1/2^184 ≤ c ∧ A < H1 ∧ H1 < 256 := by decide +kernel
/-- `RedBillSite`: `chain_chain`, `start_chain`, `merkle_sq`, `wots_sq`, `chain_merkle`, with no doubled node. -/
theorem charges : (2:ℚ)*(1/(A*2^121) + 1/2^185) ≤ c ∧ (1:ℚ)/PF + 1/(A*2^121) + 1/2^185 ≤ c ∧
  (1:ℚ)/(A*2^120) + 1/2^184 + (1/(A*2^120) + 1/2^184)^2 ≤ c ∧ (KH:ℚ)/2^144 + (1/(A*2^120) + 1/2^184)^2 ≤ c ∧
  (1:ℚ)/(A*2^121) + 1/2^185 + (1/(A*2^120) + 1/2^184) ≤ c + c/2 ∧ 0 ≤ c ∧ c * 2^127 ≤ 1 := by decide +kernel
/-- **Matched siblings**: the charge `(1 + LMAX^2/M)/M` of `matched_law` in `Match/Law.lean`, with `M = A * 2^120`. -/
theorem matched_charge : (∀ i < 5, ∀ d < 9, (ls.getD i []).getD d 0 ≤ LMAX) ∧
  (1:ℚ)/(A*2^120) * (1 + LMAX^2/(A*2^120)) + 1/2^184 + (1/(A*2^120) + 1/2^184)^2 ≤ c := by decide +kernel

/-! ### Chain starts (`RedBias`) -/
def groups : Nat := 2^28 * ((N 0 + 11) / 12) + 2^18 * ((N 1 + 11) / 12) + 2^9 * ((N 2 + 11) / 12) + (N 3 + 11) / 12
/-- A full group has 12 leaves, 13 calls and 25 coefficients. -/
theorem bias : PF < A * 2^121 ∧ 264 < PF ∧ PF^25 * 2^126 ≤ 2^(256*13) ∧ groups * 2^89 * 2 ≤ 2^126 := by decide +kernel
def dblN (_ : Nat) : Nat := 1
def prf (n : Nat) := n+(n+11)/12
def tree (l : Nat) : Nat := N l * (L l * (w l - 1) + 1 + dblN l) + prf (N l) + (N l - 2)
def tr9 (c : List Nat) (n : Nat) : Nat := ((List.range c.length).map fun j => c.getD j 0 * 2^(j+1)).sum + 2*n - 2
-- Hypothetical additional calls per middle build.
def reserve : Nat := 65757
def FS (u : Nat) : Nat := u - 2 + u*(tr9 [5,6,8,8] 16 + 1) + min (16*u) 512 * tr9 [6,7,7,4] 16 + (2049*293+512*7) + 512*146 + reserve
def opC : Nat := L 3 * 7
def sibC (l : Nat) : Nat := L l * (w l - 1) + 1 + dblN l + 13
def rows : List Nat := [tree 3 + X 3, FS 16 + 1 + X 4, FS 32 + 1 + X 5, FS 64 + 1 + X 6, tree 0 + X 0, tree 1 + X 1, tree 2 + X 2, opC,
  HB 3 + mF + 1, tree 0 + HB 0 + mT 0 + 1, tree 1 + HB 1 + mT 1 + 1, tree 2 + HB 2 + mT 2 + 1, sibC 0, sibC 1, sibC 2, FS 64 + 1 + HB 3]

theorem ws_ok : ws.all (fun x => decide (16 * x.1 * 2^16 ≤ (2^16 * x.2.1 + x.2.2.1) * BUDGET_SIGN ∧ 2^x.2.2.1 * (10^12)^(2^16) ≤ x.2.2.2^(2^16))) = true := by decide +kernel
theorem ws_n : ws.map (·.1) = rows ∧ ws.length = 16 := by decide +kernel
def z (i : Nat) : ℚ := let x := ws.getD i (0,0,0,0); (x.2.2.2 : ℚ) / 10^12 * 2^x.2.1
def Sr (l : Nat) : ℚ := SrN l / 10^10
/-- Offers to the message hash of layers 0 to 3 (`x z / y` in `MoU_le`). -/
theorem Sr_ok : ∀ l < 4, let x : ℚ := (KH * NS l : Nat) / 2^144; 0 < 1 - ZR * (1 - x) ∧ ZR * x ≤ Sr l * (1 - ZR * (1 - x)) ∧ x ≤ 1 := by decide +kernel
def sib : Nat → ℚ | 3 => 1 | l => z (12+l)
def zT (l : Nat) : ℚ := z (4+l)
/-- Most calls of a failed search below layer `l`: a few-time top (layer 0; its owners are in `z 1` to `z 3`), or a tree with its leaves. -/
def zC (l : Nat) : ℚ := z (8+l)
def f (l : Nat) : ℚ := sib l * zC l * pL l
def k (i : Nat) : ℚ := ab.getD i 0 / 10^10
def Uq (j : Nat) : ℚ := (U.getD j 0 : ℚ) / 10^6
theorem affine : Sr 0*(Sr 1*zT 0*(Sr 2*zT 1*(Sr 3*zT 2*zT 3))) ≤ k 0 ∧ Sr 0*(Sr 1*zT 0*(Sr 2*zT 1*f 3 + f 2) + f 1) + f 0 ≤ k 1 ∧
  zC 0*(zC 1*(Sr 2*zT 1*(Sr 3*zT 2*zT 3))) ≤ k 2 ∧ zC 0*(zC 1*(Sr 2*zT 1*f 3 + f 2 + sib 1) + sib 0) ≤ k 3 ∧
  (npos 0*slot 0 : Nat)/(Z:ℚ)*z 1 + (npos 1*slot 1 : Nat)/(Z:ℚ)*z 2 + (npos 2*slot 2 : Nat)/(Z:ℚ)*z 3 ≤ k 4 := by decide +kernel
theorem level : Uq 26 = 1 ∧ ∀ j < 26, ZR * ((1-acc) * Uq j + acc * ((j*(6/Z3) : ℚ) * Uq j + k 4 * (k 0 + k 1 * Uq (j+1)) +
   (j*(6/Z3)*(6/Z1)/512 : ℚ) * (z 15 * (k 2 + k 3 * Uq (j+1))))) ≤ Uq j := by decide +kernel

theorem moment_lt : z 0 * ZR * Uq 0 < 2^16 := by decide +kernel
-- Matched low 19 bits and the residue in the public key, as in #850.
def residue (x y : Nat) := (x / 524288 + y / 524288) % 5
theorem top_roundtrip (x y h t : Nat) (matchLow : x % 524288 = y % 524288)
    (_pos : 0 < t) :
    let pk := residue x y + 5*(h%(2^128/5))
    let u := x / 524288 / 5
    let restored := u / t * t + u % t
    pk < 2^128 ∧
      (restored*5 + (pk%5 + 5 - y/524288%5)%5)*524288 + y%524288 = x := by
  dsimp only
  rw [Nat.mul_comm (_ / t) t, Nat.div_add_mod]
  unfold residue
  omega

#print axioms ws_ok
#print axioms ws_n
#print axioms affine
#print axioms level
#print axioms moment_lt
end Signing2755
