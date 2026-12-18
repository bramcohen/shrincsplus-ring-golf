import Alt131
namespace Signing131
open Alt131
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 500000
-- Extra calls are charged on every middle build, including retries.
def reserve : Nat := 44453
def FS (u : Nat) := Alt131.FS u + reserve
def ws : List (Nat × Nat × Nat × Nat × Nat) := [(394675, 1, 6055, 8824, 1609036146558), (793342, 3, 5758, 14785, 1309892815816), (846900, 3, 9104, 14725, 1535031489561), (857735, 3, 10617, 15976, 1585084046568), (603641, 2, 1052, 1817, 1493788953407), (955770, 4, 823, 9868, 1059512707998), (606391, 2, 7745, 13111, 1506003732001), (154, 0, 8, 12159, 1000456159397), (817538, 3, 103, 209, 1407195687374), (1594618, 6, 11041, 13584, 1756610660220), (2138261, 9, 1781, 13150, 1098425682074), (2046345, 8, 11072, 14907, 1673348930600), (1128, 0, 2, 415, 1003346053924), (939, 0, 15, 3739, 1002784615437), (1128, 0, 2, 415, 1003346053924), (932293, 3, 349, 355, 1976706383446)]
def ab : List Nat := [12535662936061, 599080, 1852909181563883, 12804329828312, 110337595032]
def U : List Nat := [20364907262, 20452577322, 20541005387, 20630201332, 20720175204, 20810937228, 20902497807, 20994867529, 21088057170, 21182077698, 21276940277, 21372656273, 21469237257, 21566695011, 21665041530, 21764289031, 21864449955, 21965536973, 22067562993, 22170541161, 22274484872, 22379407773, 22485323738, 22592241455, 22699262900, 22660419621, 1000000]
def rows : List Nat := [tree 3 + X 3, FS 16 + 1 + X 4, FS 32 + 1 + X 5, FS 64 + 1 + X 6, tree 0 + X 0, tree 1 + X 1, tree 2 + X 2, opC,
  HB 3 + mF + 1, tree 0 + HB 0 + mT 0 + 1, tree 1 + HB 1 + mT 1 + 1, tree 2 + HB 2 + mT 2 + 1, sibC 0, sibC 1, sibC 2, FS 64 + 1 + HB 3]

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
theorem affine : Sr 0*(Sr 1*zT 0*(Sr 2*zT 1*(Sr 3*zT 2*zT 3))) ≤ k 0 ∧ Sr 0*(Sr 1*zT 0*(Sr 2*zT 1*f 3 + f 2) + f 1) + f 0 ≤ k 1 ∧
  zC 0*(zC 1*(Sr 2*zT 1*(Sr 3*zT 2*zT 3))) ≤ k 2 ∧ zC 0*(zC 1*(Sr 2*zT 1*f 3 + f 2 + sib 1) + sib 0) ≤ k 3 ∧
  (npos 0*slot 0 : Nat)/(Z:ℚ)*z 1 + (npos 1*slot 1 : Nat)/(Z:ℚ)*z 2 + (npos 2*slot 2 : Nat)/(Z:ℚ)*z 3 ≤ k 4 := by decide +kernel
theorem level : Uq 26 = 1 ∧ ∀ j < 26, ZR * ((1-acc) * Uq j + acc * ((j*(6/Z3) : ℚ) * Uq j + k 4 * (k 0 + k 1 * Uq (j+1)) +
   (j*(6/Z3)*(6/Z1)/512 : ℚ) * (z 15 * (k 2 + k 3 * Uq (j+1))))) ≤ Uq j := by decide +kernel

theorem moment_lt : z 0 * ZR * Uq 0 < 2^16 := by decide +kernel

theorem changed (u : ℕ) : FS u = Alt131.FS u + reserve := rfl
#print axioms ws_ok
#print axioms ws_n
#print axioms affine
#print axioms level
#print axioms moment_lt
end Signing131
