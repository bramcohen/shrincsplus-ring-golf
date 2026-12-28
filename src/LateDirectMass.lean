import LateDirectInvoiceRead
import Uniform2754ChainPrefixProofSliced
import Alias29ContactsPairPermute

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
open Finset Ending
noncomputable section
set_option maxHeartbeats 2500000

def common (W k d h : ℕ) :=
  W^k * (20*W*W)^h * (d.descFactorial (2*h) * (16*W)^(d-2*h))

def allowed (i : Bool) :=
  (range 5).filter fun h => i.toNat ≤ h ∧ h ≤ 3+i.toNat

def mass (W k d : ℕ) (i : Bool) :=
  ∑ h ∈ allowed i, (32 * W * Nat.choose 4 h) * common W k d h

theorem atom_le {W C A B p a b h : ℕ} (k d : ℕ)
    (hc : C ≤ W) (ho : A+B ≤ 16*W) (hp : p ≤ (20*W*W)^h) (hs : a+b = 2*h) :
    C^k * p * (∑ e ∈ range (d+1), d.choose e * (e.descFactorial a *
      (d-e).descFactorial b) * A^(e-a) * B^(d-e-b)) ≤ common W k d h := by
  rw [mergePowers, hs, common]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hc _) hp)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ho _))

theorem groups_le {W k d : ℕ} {i : Bool} {α : Type} (rows : ℕ → Finset α)
    (wt cost : ℕ → α → ℕ)
    (hwt : ∀ h ∈ allowed i, ∑ v ∈ rows h, wt h v ≤ 32*W*Nat.choose 4 h)
    (hp : ∀ h ∈ allowed i, ∀ v ∈ rows h, cost h v ≤ common W k d h) :
    (∑ h ∈ allowed i, ∑ v ∈ rows h, wt h v * cost h v) ≤ mass W k d i := by
  unfold mass
  refine sum_le_sum fun h hh => ?_
  refine le_trans ?_ (Nat.mul_le_mul_right _ (hwt h hh))
  rw [sum_mul]
  exact sum_le_sum fun v hv => Nat.mul_le_mul_left _ (hp h hh v hv)

theorem sum_pos {c k e l N : ℕ} (hc : c < 4) (i o : Bool) (h : k+e+l ≤ N) :
    (∑ s ∈ range (N+1), Ending.digit (Ending.pair 8 c k e l i o) false s) =
      Ending.pair 8 c k e l i o false 1 := by
  let p := fun j : Bool => if j then l else e
  let F := Ending.pair 8 c k e l i o
  have eq : unsigned 8 c 16 k i p o false = F false := by
    funext R
    exact sumBits 8 c 16 k p R i o false (by decide) hc
  have hp := (unsignedDegree 8 c 16 k i p o false).weaken h
  rw [eq] at hp
  have z : F false 1 < Ending.size F := by unfold Ending.size; omega
  have v := hp.read z 1
  simp only [Nat.cast_one,one_pow,mul_one] at v
  change (∑ s ∈ range (N+1), Ending.digit F false s) = F false 1
  unfold Ending.digit
  exact_mod_cast v.symm

theorem sliced_zero {c k e l : ℕ} (hc : c < 4) (i o : Bool) (s : Fin 29)
    (hs : k+e+l < s.val) : sliced c k i e l o s = 0 := by
  have h := sum_pos (k:=k) (e:=e) (l:=l) (N:=s.val) hc i o (by omega)
  have g := sum_pos (k:=k) (e:=e) (l:=l) (N:=s.val-1) hc i o (by omega)
  rw [Nat.sub_add_cancel (by omega)] at g
  rw [sum_range_succ, g] at h
  rw [← slicedEq 8 c (by decide) hc]
  change Ending.digit (Ending.pair 8 c k e l i o) false s.val -
    Ending.digit (Ending.pair 8 c k e l i o) true s.val = 0
  omega

theorem sliced_sum {c k e l : ℕ} (hc : c < 4) (i o : Bool) (h : k+e+l ≤ 28) :
    (∑ s : Fin 29, sliced c k i e l o s) ≤ Ending.pair 8 c k e l i o false 1 := by
  rw [← slicedEq 8 c (by decide) hc, ← sum_pos hc i o h, ← Fin.sum_univ_eq_sum_range]
  exact sum_le_sum fun _ _ => Nat.sub_le _ _

theorem column_zero {c k d : ℕ} (hc : c < 4) (i : Bool) (s : Fin 29)
    (hs : k+d < s.val) : column (sliced c k i) d s = 0 := by
  refine sum_eq_zero fun e he => ?_
  have ed := Nat.le_of_lt_succ (mem_range.mp he)
  rw [sum_eq_zero (fun o _ => sliced_zero hc i o s (by omega : k+e+(d-e) < s.val)), mul_zero]

theorem column_sum {c k d : ℕ} (hc : c < 4) (i : Bool) (h : k+d ≤ 28) :
    (∑ s : Fin 29, column (sliced c k i) d s) ≤
      ∑ e ∈ range (d+1), d.choose e * ∑ o : Bool, Ending.pair 8 c k e (d-e) i o false 1 := by
  unfold column
  rw [sum_comm]
  refine sum_le_sum fun e he => ?_
  have ed := Nat.le_of_lt_succ (mem_range.mp he)
  rw [← mul_sum, sum_comm]
  exact Nat.mul_le_mul_left _ (sum_le_sum fun o _ => sliced_sum hc i o (by omega))

theorem maximum_le {A : RateTable 28} {k d n : ℕ} {J : TailTable} {M P : ℕ}
    (same : ∀ o s, J o (k+d) s = J false (k+d) s)
    (support : ∀ s : Fin 29, k+d < s.val → column A d s = 0)
    (fee : (∑ s : Fin 29, column A d s) ≤ M)
    (top : ∀ s ≤ k+d, J false (k+d) s ≤ P) :
    blend (piece J A n k) d ≤ M * P := by
  rw [blend_eq J A n k d (fun _ => same)]
  split
  · refine le_trans ?_ (Nat.mul_le_mul_right _ fee)
    rw [sum_mul]
    refine sum_le_sum fun s _ => ?_
    by_cases h : s.val ≤ k+d
    · exact Nat.mul_le_mul_left _ (top _ h)
    rw [support s (by omega), zero_mul, zero_mul]
  exact Nat.zero_le _

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
