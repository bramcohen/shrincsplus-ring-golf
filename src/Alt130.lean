import Signing2755
import Fraction
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
-- Numerical lemmas adapted from #850 Match/Next60Num.lean.
namespace Alt130
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 500000
open ShrincsGolfCandidate.S2795.FracCodec
export Signing2755 (coef slot ZR BUDGET_SIGN A N deep L w B ER O1 O3 RAW W1 W2 W3 V NX NS CT CR q SrN mF mT counts fM foldBad badCnt coef2 rule_counts KH carries dead_room room room0 skips Z1 Z3 Z npos base Q1 Q2 Q3 pL rad salt X HB ls LMAX H1 PSUB c guard matched_charge groups dblN prf tree opC sibC residue top_roundtrip)
def T_MSG : Nat := 140000
def K_MSG : Nat := 3090

def acc : ℚ := (2^RAW * base * 255^12 * (Q2 * K_MSG) : Nat) / 2^256

def tail := rad 1 390 91 79
theorem fits : 2^1240 < tail.prod ∧ tail.prod ≤ 2^1248 ∧
    2599+156=2755 := by decide +kernel
theorem packed {xs : List Nat} (h : valid tail xs = true) :
    encode tail xs < 2^1248 ∧ decodeChecked tail (encode tail xs) = some xs :=
  ⟨lt_of_lt_of_le (encode_lt h) fits.2.1, decodeChecked_encode h⟩
theorem dimensions : K_MSG = Q1*Q3/T_MSG ∧ A*2^120 ≤ 5*2^19*T_MSG*390*2^80 ∧
    (∀ i < 4, A*2^119 ≤ CT i*(if i%2=0 then 91 else 79)*2^104) ∧
    12*512*110 - 16326 - (2049*293+512*7) = 55573 ∧
    2+(40+37+12*34+44)+37+4+(V 0+V 1+V 2+V 3)+4+2 = 2254 ∧
    2254*5024 ≤ 4121*2755 := by decide +kernel
def ws : List (Nat × Nat × Nat × Nat) := [(394675, 1, 11243, 1609060154152), (748889, 3, 3270, 1148367941360), (802447, 3, 7019, 1345745649753), (813282, 3, 7777, 1389600723358), (603641, 2, 9486, 1493792222807), (955770, 4, 1367, 1059537800349), (606391, 2, 9679, 1506039153653), (154, 0, 11, 1000465478114), (718725, 3, 1158, 1050210635421), (1570849, 6, 11654, 1637283001796), (1992642, 8, 8410, 1427316879575), (2011209, 8, 9710, 1508015614872), (1128, 0, 79, 1003347792755), (939, 0, 66, 1002796120742), (1128, 0, 79, 1003347792755), (887840, 3, 12996, 1732929412861)]
def U : List Nat := [19545842874, 19641869854, 19738844982, 19836782373, 19935696421, 20035601813, 20136513529, 20238446852, 20341417378, 20445441021, 20550534022, 20656712960, 20763994755, 20872396683, 20981936383, 21092631863, 21204501518, 21317564131, 21431838891, 21547345399, 21664103683, 21782134204, 21901457867, 22022093903, 22143579427, 22160478965, 1000000]
def ab : List Nat := [11795309208638, 457453, 1251507002030602, 8930194862369, 96925067116]
def PF : Nat := A * 2^121 - PSUB
theorem charges : (2:ℚ)*(1/(A*2^121) + 1/2^185) ≤ c ∧ (1:ℚ)/PF + 1/(A*2^121) + 1/2^185 ≤ c ∧
  (1:ℚ)/(A*2^120) + 1/2^184 + (1/(A*2^120) + 1/2^184)^2 ≤ c ∧ (KH:ℚ)/2^144 + (1/(A*2^120) + 1/2^184)^2 ≤ c ∧
  (1:ℚ)/(A*2^121) + 1/2^185 + (1/(A*2^120) + 1/2^184) ≤ c + c/2 ∧ 0 ≤ c ∧ c * 2^127 ≤ 1 := by decide +kernel

theorem bias : PF < A * 2^121 ∧ 264 < PF ∧ PF^25 * 2^126 ≤ 2^(256*13) ∧ groups * 2^89 * 2 ≤ 2^126 := by decide +kernel
def tr9 (c : List Nat) (n : Nat) : Nat := ((List.range c.length).map fun j => c.getD j 0 * 2^(j+1)).sum + 2*n - 2
def FS (u : Nat) : Nat := u - 2 + u*(tr9 [5,6,8,8] 16 + 1) + min (16*u) 512 * tr9 [6,7,7,4] 16 + (2049*293+512*7) + 512*146
def rows : List Nat := [tree 3 + X 3, FS 16 + 1 + X 4, FS 32 + 1 + X 5, FS 64 + 1 + X 6, tree 0 + X 0, tree 1 + X 1, tree 2 + X 2, opC,
  HB 3 + mF + 1, tree 0 + HB 0 + mT 0 + 1, tree 1 + HB 1 + mT 1 + 1, tree 2 + HB 2 + mT 2 + 1, sibC 0, sibC 1, sibC 2, FS 64 + 1 + HB 3]

theorem ws_ok : ws.all (fun x => decide (16 * x.1 * 2^14 ≤ (2^14 * x.2.1 + x.2.2.1) * BUDGET_SIGN ∧ 2^x.2.2.1 * (10^12)^(2^14) ≤ x.2.2.2^(2^14))) = true := by decide +kernel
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

end Alt130
