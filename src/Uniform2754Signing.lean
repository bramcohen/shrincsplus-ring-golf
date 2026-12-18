import Alt131
import Alias29Cycles

/-! Exact rational Alias29 moment certificate. Adapted for Uniform2754 by uniform2754_sign.py. -/
namespace Uniform2754.Signing
open Alt131
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 500000
def reserve : Nat := 3508
def acceptance : ℚ := (2^RAW * base * 255^12 * (Q2 * 4379) : Nat) / 2^256
def letters : List ℕ := [8,8,8,8,8,8,7,7,7]
def caps44 := [7,7,7,7,6,6,6,6] ++ letters.flatMap (List.replicate 4)
def build (u : ℕ) := ((List.range 46).drop 2).map (fun j =>
  min (u*2^(j+1)) 2049 * ((caps44 ++ [11,35]).getD j 0+1)) |>.sum
def FS (u : Nat) := build u + reserve

def fee (i : ℕ) := ([33024, 36375, 35769, 12478, 31179, 34655, 45515] : List ℕ).getD i 0
def hard (i : ℕ) := ([124152, 155688, 146200, 82234] : List ℕ).getD i 0
def ws : List (Nat × Nat × Nat × Nat × Nat) := [(394847, 1, 11254, 16383, 1609855920689), (814831, 3, 5495, 11418, 1395960058397), (832138, 3, 1906, 3433, 1469371842734), (856317, 3, 8602, 13063, 1578441847207), (604969, 2, 259, 443, 1499675239022), (957032, 4, 164, 1847, 1063479804467), (607714, 2, 461, 773, 1511915749976), (154, 0, 8, 12159, 1000456159397), (804416, 3, 4617, 10571, 1353561979320), (1594618, 6, 11041, 13584, 1756610660220), (2140565, 9, 2098, 14441, 1105945887217), (2046345, 8, 11072, 14907, 1673348930600), (1128, 0, 2, 415, 1003346053924), (939, 0, 15, 3739, 1002784615437), (1128, 0, 2, 415, 1003346053924), (893036, 3, 5843, 7166, 1759759378415)]
def ab : List Nat := [12681770911367, 593148, 1795983757843142, 12316307149525, 113432741343]
def U : List Nat := [20354521057, 20438158690, 20522486422, 20607512832, 20693246639, 20779696711, 20866872062, 20954781860, 21043435428, 21132842246, 21223011957, 21313954369, 21405679459, 21498197376, 21591518447, 21685653177, 21780612256, 21876406563, 21973047167, 22070545336, 22168912537, 22268160444, 22368300923, 22469342764, 22570647999, 22549261017, 1000000]
def rows : List Nat := [tree 3 + fee 3, FS 16 + 1 + fee 4, FS 32 + 1 + fee 5, FS 64 + 1 + fee 6, tree 0 + fee 0, tree 1 + fee 1, tree 2 + fee 2, opC,
  hard 3 + mF + 1, tree 0 + hard 0 + mT 0 + 1, tree 1 + hard 1 + mT 1 + 1, tree 2 + hard 2 + mT 2 + 1, sibC 0, sibC 1, sibC 2, FS 64 + 1 + hard 3]

theorem ws_ok : ws.all (fun x =>
  let d := x.2.2.2.1
  decide (0 < d ∧ 16*x.1*d ≤ (d*x.2.1 + x.2.2.1)*BUDGET_SIGN ∧
          2^x.2.2.1 * (10^12)^d ≤ x.2.2.2.2^d)) = true := by decide +kernel
theorem ws_n : ws.map (·.1) = rows ∧ ws.length = 16 := by decide +kernel
def z (i : Nat) : ℚ := let x := ws.getD i (0,0,0,1,0); (x.2.2.2.2 : ℚ) / 10^12 * 2^x.2.1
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

def numer : Nat → Nat | 0 => 745 | 1 => 820 | _ => 828
def wt (i : ℕ) : ℚ := (npos i*numer i : Nat) / (29*Z : ℚ)
def avg := wt 0*z 1 + wt 1*z 2 + wt 2*z 3

theorem profile :
    tree 3 = 382369 ∧ tree 3 + 12511 + 3 + 380 = 395263 ∧
    build 16 = 780143 ∧ build 32 = 793974 ∧ build 64 = 807293 ∧
    (∀ i < 3, hard i = Alias29.Cycles.hard i) ∧
    (∀ i < 3, ([56890,63258,82234] : List ℕ).getD i 0 ≤ hard 3) ∧
    (∀ i < 3, mT i = ([898520,1064219,1328199] : List ℕ).getD i 0) ∧
    mF = 722181 := by decide +kernel

theorem owner_fees :
    FS 16 + 1 + fee 4 ≥ FS 64 + 1 ∧ FS 32 + 1 + fee 5 ≥ FS 64 + 1 ∧
    fee 4 = 31179 ∧ fee 5 = 34655 ∧ fee 6 = 45515 ∧ hard 3 = 82234 ∧
    4379 = 29 * 151 ∧ 4379 * 98791 ≤ 432609216 := by decide +kernel

theorem mass :
    Z1 = 4992 ∧ Z3 = 2160 ∧ 0 < acceptance ∧ acceptance < 1 ∧
    acceptance = (2^81*39*135*255^15*16773*4379 : ℚ)/2^256 ∧
    wt 0 + wt 1 + wt 2 = 1 ∧ wt 0 = 745/1044 ∧ wt 1 = 943/3393 ∧ wt 2 = 115/13572 ∧
    (∀ i < 3, numer i ≤ 29*36) ∧
    (∀ i < 2, 960*numer i + 32*numer (i+1) ≤ 29*6*Z1) := by decide +kernel

def fresh (u : ℚ) := Sr 0*(Sr 1*zT 0*(Sr 2*zT 1*(Sr 3*zT 2*zT 3+f 3*u)+f 2*u)+f 1*u)+f 0*u
def reused (u : ℚ) := zC 0*(zC 1*(Sr 2*zT 1*(Sr 3*zT 2*zT 3+f 3*u)+f 2*u+sib 1*u)+sib 0*u)
def step (j : ℕ) (v u : ℚ) :=
  ZR*((1-acceptance)*v+acceptance*((j*(6/Z3) : ℚ)*v+avg*fresh u+
    (j*(6/Z3)*(6/Z1)/512 : ℚ)*(z 15*reused u)))
def upper (j : ℕ) (v u : ℚ) :=
  ZR*((1-acceptance)*v+acceptance*((j*(6/Z3) : ℚ)*v+k 4*(k 0+k 1*u)+
    (j*(6/Z3)*(6/Z1)/512 : ℚ)*(z 15*(k 2+k 3*u))))

theorem affine : fresh 0 ≤ k 0 ∧ fresh 1 - fresh 0 ≤ k 1 ∧
    reused 0 ≤ k 2 ∧ reused 1 - reused 0 ≤ k 3 ∧ avg ≤ k 4 := by decide +kernel
theorem level : Uq 26 = 1 ∧ ∀ j < 26, upper j (Uq j) (Uq (j+1)) ≤ Uq j := by decide +kernel
theorem exact_level : ∀ j < 26, step j (Uq j) (Uq (j+1)) ≤ Uq j := by decide +kernel
theorem signs : (∀ l < 4, 1 ≤ Sr l ∧ 1 ≤ zT l ∧ 1 ≤ zC l ∧ 1 ≤ sib l ∧ 0 ≤ f l) ∧
    (∀ j ≤ 26, 1 ≤ Uq j) ∧ (∀ i < 5, 0 ≤ k i) ∧ (∀ s < 3, z (1+s) ≤ z 15) ∧
    1 ≤ ZR ∧ 0 ≤ avg ∧ 1 ≤ z 15 ∧ 1 ≤ z 0 := by decide +kernel
theorem denom : ∀ j : ℕ, j < 26 → 0 < (1/ZR : ℚ) - 1 + acceptance - acceptance*j*(6/Z3) := by decide +kernel
theorem zr_ok : 1 + 16*693147181/(3744996*10^9) + (16*693147181/(3744996*10^9))^2 ≤ ZR :=
  by decide +kernel
theorem moment_value : z 0*ZR*Uq 0 = 65535886549446773385234728065014121/1000000000000000000000000000000 := by decide +kernel
theorem moment_lt : z 0*ZR*Uq 0 < 2^16 := by decide +kernel
#print axioms ws_ok
#print axioms profile
#print axioms exact_level
#print axioms moment_lt
end Uniform2754.Signing
