import Alias29RowMass
import Alias29BiPack
namespace Short2755.Primary.RootGame.Alias29.Paths
open Contacts Finset _root_.Alias29.Radix
open scoped Classical
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
set_option exponentiation.threshold 3000
def base : ℕ := 2^136
def multi (b f : ℕ) := _root_.Alias29.CDF.acc (fun i => bin (radix b) f i * base^i) 12
def code (b start boost k a c : ℕ) :=
  gridValue b (multi b) (productAt b (base^12) start boost k a c)
variable {H A : Type} [Fintype H] [DecidableEq H] [Fintype A]
variable (d : H → A → Draw) (w : Path) (b : ℕ) (wt : H → A → ℕ)
noncomputable def entry (s : H → A) (i : Fin 12) :=
  bin (radix b) (passCount d w (4*b) (digitAt b) s) i * ∏ j, wt j (s j)
theorem same (s : H → A) :
    rankMass d w (4*b) (digitAt b) wt (multi b) s = zipRow base (entry d w b wt s) := by
  rw [rankMass,multi,_root_.Alias29.CDF.acc_eq,← Fin.sum_univ_eq_sum_range,sum_mul,zipRow]
  apply sum_congr rfl
  intro i _
  unfold entry
  ring

variable (start boost k a c : ℕ) (e : H ≃ Groups k a c)
    (h : ∀ j, fits d w b wt j (profiles start boost k a c (e j)))
    (hd : ∀ j z (i : Fin 4), (d j z).digit (4*b+i.val) ≤ cap b)
    (hs : start ≤ 4) (hb : boost = 0 ∨ boost = 2) (ht : k+a+c ≤ 6)
include h hd
theorem codeEq : (code b start boost k a c : ℚ) =
    (pack (base^12) (fun s => zipRow base (entry d w b wt s)) (survivors d w (4*b)) : ℚ) := by
  rw [code,valueEq d w b wt (multi b) _ _ (compatibleProfiles d w b wt _ _ _ _ _ _ e h),
    exactRanks _ _ _ _ _ _ _ hd (fun z i => bounded b z _)]
  simp_rw [funext (same d w b wt)]

include hs hb ht
theorem space : (∑ s, ∑ i, entry d w b wt s i) < base := by
  have lim (s : H → A) (i : Fin 12) :
      bin (radix b) (passCount d w (4*b) (digitAt b) s) i ≤ 8388608 := by
    have g : passCount d w (4*b) (digitAt b) s ≤ 2048 := by
      refine (card_le_univ _).trans ?_
      rw [Fintype.card_fin]
      exact (limits b).2
    unfold bin
    split
    · exact (Nat.sub_le _ _).trans (by omega)
    · exact (min_le_left _ _).trans ((Nat.sub_le _ _).trans (by omega))
  calc
    _ ≤ ∑ s : H → A, ∑ _ : Fin 12, 8388608 * ∏ j, wt j (s j) :=
      sum_le_sum (fun s _ => sum_le_sum fun i _ => Nat.mul_le_mul_right _ (lim s i))
    _ = 12 * (8388608 * ∑ s : H → A, ∏ j, wt j (s j)) := by
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_sum]
    _ ≤ 12 * (8388608 * 262144^6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (totalBound d w b wt start boost k a c e h hd hs hb ht))
    _ < base := by decide +kernel

theorem get (u : ℕ) (hu : u ≤ 6) (i : Fin 12) :
    unpack base (code b start boost k a c).toNat (i.val+12*u) =
      atDegree (fun s => entry d w b wt s i) (survivors d w (4*b)) u := by
  have he := codeEq d w b wt start boost k a c e h hd
  have j : code b start boost k a c =
      (pack (base^12) (fun s => zipRow base (entry d w b wt s)) (survivors d w (4*b)) : ℤ) := by
    exact_mod_cast he
  rw [j,Int.toNat_natCast]
  refine recoverTwo base _ _ ?_ (space d w b wt start boost k a c e h hd hs hb ht) u hu i
  intro s
  have hh : survivors d w (4*b) s ≤ ∑ _ : H, 1 :=
    sum_le_sum fun j _ => by unfold Contacts.residue; split <;> omega
  have n := Fintype.card_congr e
  simp only [Groups,Fintype.card_sum,Fintype.card_fin] at n
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at hh
  omega
#print axioms get
end Short2755.Primary.RootGame.Alias29.Paths
