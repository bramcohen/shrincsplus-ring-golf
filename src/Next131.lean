import Alt131
namespace SigningNext131
open Alt131
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 500000
-- Extra calls are charged on every middle build, including retries.
def reserve : Nat := 44454
def FS (u : Nat) := Alt131.FS u + reserve
def ws : List (Nat × Nat × Nat × Nat × Nat) := [(394675, 1, 6746, 9831, 1609036133698), (793343, 3, 5753, 14772, 1309896677854), (846901, 3, 6571, 10628, 1535035997207), (857736, 3, 10849, 16325, 1585088676287), (603641, 2, 9479, 16372, 1493788918597), (955770, 4, 926, 11103, 1059512701292), (606391, 2, 2484, 4205, 1506003713064), (154, 0, 9, 13679, 1000456155225), (817538, 3, 8068, 16371, 1407195402297), (1594618, 6, 3278, 4033, 1756610637992), (2138261, 9, 1987, 14671, 1098425678124), (2046345, 8, 10893, 14666, 1673348925292), (1128, 0, 77, 15978, 1003345949038), (939, 0, 56, 13959, 1002784602116), (1128, 0, 77, 15978, 1003345949038), (932294, 3, 11229, 11422, 1976712127870)]
def ab : List Nat := [12535662354694, 599079, 1852908739991810, 12804326893346, 110337919880]
def U : List Nat := [20364966299, 20452636624, 20541064956, 20630261171, 20720235316, 20810997614, 20902558470, 20994928472, 21088118395, 21182139208, 21277002075, 21372718361, 21469299639, 21566757688, 21665104506, 21764352309, 21864513538, 21965600863, 22067627193, 22170605674, 22274549702, 22379472923, 22485389210, 22592307253, 22699329021, 22660485284, 1000000]
def rows : List Nat := [tree 3 + X 3, FS 16 + 1 + X 4, FS 32 + 1 + X 5, FS 64 + 1 + X 6, tree 0 + X 0, tree 1 + X 1, tree 2 + X 2, opC,
  HB 3 + mF + 1, tree 0 + HB 0 + mT 0 + 1, tree 1 + HB 1 + mT 1 + 1, tree 2 + HB 2 + mT 2 + 1, sibC 0, sibC 1, sibC 2, FS 64 + 1 + HB 3]

theorem ws_ok : ws.all (fun x =>
  let d := x.2.2.2.1
  decide (0 < d ∧ 16*x.1*d ≥ (d*x.2.1 + x.2.2.1)*BUDGET_SIGN ∧
          2^x.2.2.1 * (10^12)^d ≥ x.2.2.2.2^d)) = true := by decide +kernel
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
theorem affine : Sr 0*(Sr 1*zT 0*(Sr 2*zT 1*(Sr 3*zT 2*zT 3))) ≥ k 0 ∧ Sr 0*(Sr 1*zT 0*(Sr 2*zT 1*f 3 + f 2) + f 1) + f 0 ≥ k 1 ∧
  zC 0*(zC 1*(Sr 2*zT 1*(Sr 3*zT 2*zT 3))) ≥ k 2 ∧ zC 0*(zC 1*(Sr 2*zT 1*f 3 + f 2 + sib 1) + sib 0) ≥ k 3 ∧
  (npos 0*slot 0 : Nat)/(Z:ℚ)*z 1 + (npos 1*slot 1 : Nat)/(Z:ℚ)*z 2 + (npos 2*slot 2 : Nat)/(Z:ℚ)*z 3 ≥ k 4 := by decide +kernel
theorem level : Uq 26 = 1 ∧ ∀ j < 26, ZR * ((1-acc) * Uq j + acc * ((j*(6/Z3) : ℚ) * Uq j + k 4 * (k 0 + k 1 * Uq (j+1)) +
   (j*(6/Z3)*(6/Z1)/512 : ℚ) * (z 15 * (k 2 + k 3 * Uq (j+1))))) ≥ Uq j := by decide +kernel

theorem moment_ge : z 0 * ZR * Uq 0 ≥ 2^16 := by decide +kernel

theorem denom : ∀ j : ℕ, j < 26 →
    0 < (1/ZR : ℚ) - 1 + acc - acc*j*(6/Z3) := by decide +kernel
theorem changed (u : ℕ) : FS u = Alt131.FS u + reserve := rfl
#print axioms ws_ok
#print axioms ws_n
#print axioms affine
#print axioms level
#print axioms moment_ge
end SigningNext131
