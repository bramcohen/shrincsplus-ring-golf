import Uniform2752QuietFinal
import Uniform2752QuietExCnt
namespace Uniform2754.ChainDetailed.Product.DarkSurvival44
open Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000
def bbOf (c : Bool) : ℕ := if c then 2047 else 2049
def sOf (c : Bool) (r : ℕ) : ℕ :=
 if c then (if r = 0 then 1025 else 1024) else (if r = 0 then 1024 else 1025)
theorem exSum_cnt (c : Bool) (N : ℕ → ℕ) (r : ℕ) (hr : r < 2049) :
  exSum c N r = cnt (bbOf c) 3 r * N (sOf c r) := by
 cases c
 · exact exSum_cnt_false N r hr
 · exact exSum_cnt_true N r hr
theorem Ndp_le (cs : ℕ → Bool) (N0 : ℕ → ℕ) (hz : N0 0 = 0) (h1 : ∀ r, r < 2049 → N0 r ≤ 1) :
  ∀ n r, r < 2049 → Ndp cs N0 n r ≤ 2 ^ n := by
 intro n
 induction n with
 | zero =>
   intro r hr
   exact h1 r hr
 | succ n ih =>
   intro r hr
   have hrec := Ndp_rec cs N0 hz n r hr
   simp only [U] at hrec
   have a1 := ih ((1025 * (r + (cs n).toNat)) % 2049) (Nat.mod_lt _ (by decide))
   have a2 := ih ((1025 * (r + (cs n).toNat + 2048)) % 2049) (Nat.mod_lt _ (by decide))
   have h4 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
   omega
theorem ndp_survivors_le_max (u k0 : ℕ) (hu : u * 2 ^ k0 = 2048) (hk : k0 ≤ 44)
  (cs : ℕ → Bool) (N0 : ℕ → ℕ) (hz : N0 0 = 0) (h1 : ∀ r, r < 2049 → N0 r ≤ 1)
  (b0 b1 kk : ℕ) (hb0 : 1 ≤ b0) (hb1 : 1 ≤ b1)
  (h0 : ∀ r, r < 2049 → 2 ^ 0 - N0 r = cnt b0 (2 ^ k0) r + cnt b1 1 r)
  (h01 : 2049 * kk ≤ b0 + (2 ^ k0 - 1)) (h02 : b0 + 2 ^ k0 ≤ 2049 * kk + (2 ^ k0 - 1) + 1) :
  ∑ r ∈ range 2049, Ndp cs N0 (44 - k0) r ≤ darkSurvivorsMax u k0 := by
 refine survivors_le_max u k0 hu hk (fun n => (cs n).toNat) (fun i => toNat_le _)
  (fun n => exSum (cs n) (Ndp cs N0 n)) (Ndp cs N0) (Ndp_le cs N0 hz h1)
  (fun n r hr => Ndp_rec cs N0 hz n r hr) b0 b1 kk hb0 hb1 (fun r hr => h0 r hr) h01 h02
  (fun n => bbOf (cs n)) (fun i => ?_) (fun i => ?_) (fun n r => sOf (cs n) r) (fun i r _ => ?_)
  (fun i r hr => exSum_cnt (cs i) (Ndp cs N0 i) r hr)
 · unfold bbOf
   split_ifs <;> omega
 · refine ⟨1, ?_⟩
   unfold bbOf
   split_ifs <;> omega
 · unfold sOf
   split_ifs <;> simp
#print axioms Ndp_le
#print axioms ndp_survivors_le_max
end Uniform2754.ChainDetailed.Product.DarkSurvival44
