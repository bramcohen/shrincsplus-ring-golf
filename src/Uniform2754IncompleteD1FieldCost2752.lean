import Uniform2754IncompleteD1Round2752
import Uniform2754IncompleteD1FullAudit

/-! See docs/reduction/D1Fields2752.md. -/
namespace Uniform2754.D1.Fresh.Fields2752
open Round2752
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 4096

abbrev Caps := ℕ × ℕ → ℕ → ℕ

def cost (u q : ℕ) (anchors : List ℕ) (X : Caps) (z : ℕ × ℕ) :=
  let p := bracket q anchors
  let v := blend u z.1 q p.1 p.2 (X z)
  let d := u^q * v.2
  (2^64 * den u q z.1 * v.1 + d - 1) / d

theorem ceiling {n d : ℕ} (hd : 0 < d) : n ≤ ((n+d-1)/d)*d := by
  have h : (n+d-1)/d < (n+d-1)/d + 1 := Nat.lt_succ_self _
  rw [Nat.div_lt_iff_lt_mul hd,Nat.succ_mul] at h
  omega

theorem price {u q : ℕ} (hu : 1 < u) (hq : q ≤ 28) (anchors : List ℕ)
    (X : Caps) (z : ℕ × ℕ) (hz : z.1 ≤ q) :
    selectedPrice u z.1 q anchors (fun b => (X z b : ℚ) / 2^256) * 2^320 ≤
      cost u q anchors X z := by
  apply Round2752.sound hu hz hq
  apply decide_eq_true
  exact ceiling (Nat.mul_pos (pow_pos (by omega : 0 < u) _)
    (blendPos hu hz (bracketSpec q hq anchors).2.1 (X z)))

def audit (u q : ℕ) (anchors : List ℕ) (X : Caps) (r t a b x : ℕ) :=
  fullAudit q 640 (2^320) r t a b x (cost u q anchors X)

def sample (x : ℕ) :=
  audit 16 4 [3,5] (fun z _ => if z.1 = 0 then 1 else 0) 1 2048 1 (2^128) x

theorem witness :
    sample (1 + 2^352 + 2^704 + 2^1056 + 2^1408) = true ∧ sample 0 = false := by
  decide +kernel

#print axioms ceiling
#print axioms price
#print axioms witness
end Uniform2754.D1.Fresh.Fields2752
