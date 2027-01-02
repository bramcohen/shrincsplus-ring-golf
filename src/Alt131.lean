import Signing2755
import Fraction
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
-- Numerical lemmas adapted from #850 Match/Next60Num.lean.
namespace Alt131
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 500000
open ShrincsGolfCandidate.S2795.FracCodec
export Signing2755 (slot ZR BUDGET_SIGN T_MSG K_MSG N deep L w B ER O1 O3 RAW W1 W2 W3 fM foldBad badCnt coef2 Z1 Z3 Z npos base Q1 Q2 Q3 acc X HB ls LMAX dblN prf tree opC sibC residue top_roundtrip)
def coef (w L V : Nat) : Nat := ((2^(160*w) - 1) / (2^160 - 1)) ^ L / 2^(160*V) % 2^160
def A : Nat := 131
def V : Nat → Nat | 0 => 435 | 1 => 396 | 2 => 435 | _ => 396
def NX : Nat → Nat | 0 => 3200990800998976256042389329134010 | 1 => 3133848225165727269093951078903182 | 2 => 3200990800998976256042389329134010 | _ => 3133848225165727269093951078903182
def NS : Nat → Nat | 0 => 3175861515109864899717998550155069 | 1 => 3089883506632881413298038410816853 | 2 => 3175861515109864899717998550155069 | _ => 3089883506632881413298038410816853
def CT : Nat → Nat | 0 => 54398 | 1 => 55563 | 2 => 54398 | _ => 55563
def CR : Nat → Nat | 0 => 722081 | 1 => 898420 | 2 => 1064119 | _ => 1328099
def q : Nat → Nat | 0 => 78505 | 1 => 140290 | 2 => 78505 | _ => 140290
def SrN : Nat → Nat | 0 => 11938438556 | 1 => 12003181686 | 2 => 11938438556 | _ => 12003181686
def mF : Nat := CR 0 + 100
def mT (l : Nat) : Nat := CR (l+1) + 100
theorem counts : ∀ l < 4, coef (w l) (L l) (V l) = NX l := by decide +kernel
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

def pL (l : Nat) : ℚ := 1/2^B l + (q l / 10^7)^14
def rad (extra top x y : Nat) :=
  [1,1,1,1,10,9,10,12,422,top,x,y,x,y,8,2^extra,135] ++ List.replicate 168 A
def tail := rad 0 509 79 78
theorem fits : 2^1240 < tail.prod ∧ tail.prod ≤ 2^1248 ∧
    2599+156=2755 := by decide +kernel
theorem packed {xs : List Nat} (h : valid tail xs = true) :
    encode tail xs < 2^1248 ∧ decodeChecked tail (encode tail xs) = some xs :=
  ⟨lt_of_lt_of_le (encode_lt h) fits.2.1, decodeChecked_encode h⟩
theorem salt (r : Nat) (h : r < 2^92) :
    r%2^88 + (r/2^88%16)*2^88 + (r/2^92)*2^92 = r ∧ r/2^92 < 1 := by omega
theorem dimensions : K_MSG = Q1*Q3/T_MSG ∧ A*2^120 ≤ 5*2^19*T_MSG*509*2^80 ∧
    (∀ i < 4, A*2^119 ≤ CT i*(if i%2=0 then 79 else 78)*2^104) ∧
    12*512*110 - 16326 - (2049*293+512*7) = 55573 ∧
    2+(40+37+12*34+44)+37+4+(V 0+V 1+V 2+V 3)+4+2 = 2240 ∧
    2240*5024 ≤ 4121*2755 := by decide +kernel
def ws : List (Nat × Nat × Nat × Nat) := [(394675, 1, 11243, 1609060154152), (748889, 3, 3270, 1148367941360), (802447, 3, 7019, 1345745649753), (813282, 3, 7777, 1389600723358), (603641, 2, 9486, 1493792222807), (955770, 4, 1367, 1059537800349), (606391, 2, 9679, 1506039153653), (154, 0, 11, 1000465478114), (817538, 3, 8075, 1407230724159), (1594618, 6, 13317, 1756623702732), (2138261, 9, 2220, 1098471962597), (2046345, 8, 12170, 1673417991921), (1128, 0, 79, 1003347792755), (939, 0, 66, 1002796120742), (1128, 0, 79, 1003347792755), (887840, 3, 12996, 1732929412861)]
def U : List Nat := [17924101466, 18000828868, 18078215888, 18156271072, 18235003111, 18314420851, 18394533289, 18475349583, 18556879051, 18639131178, 18722115616, 18805842190, 18890320904, 18975561939, 19061575663, 19148372632, 19235963596, 19324359502, 19413571500, 19503610946, 19594489407, 19686218669, 19778810722, 19872274511, 19966000402, 19946823521, 1000000]
def ab : List Nat := [12561471628347, 600287, 1856747799431461, 12830276780791, 96925067116]
def H1 : Nat := 135
def PSUB : Nat := 33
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

end Alt131
