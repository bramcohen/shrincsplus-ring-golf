import Alias29ContactsFactors
import Alias29PayCases
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096

def widthTest (u b : ℕ) := decide (0 < den u b ∧ den u b ≤ 2^23 ∧
  2048 ∣ den u b ∧ num u b ≤ den u b)
theorem rateInfo {u b : ℕ} (hu : Width u) (hb : b < 11) :
    0 < den u b ∧ den u b ≤ 2^23 ∧ 2048 ∣ den u b ∧ num u b ≤ den u b := by
  have h : ∀ i : Fin 11, widthTest u i = true := by
    rcases hu with rfl|rfl|rfl <;> decide +kernel
  exact of_decide_eq_true (h ⟨b,hb⟩)
def scaled (u b age : ℕ) (tag late : Bool) :=
  if age=0 then den u b else if age=1 ∨ (age=2 ∧ late=false) then 0 else
  if age<4 then if tag then den u b/1024 else den u b/2048 else num u b
theorem scaledOk {u b : ℕ} (hu : Width u) (hb : b < 11) (age : ℕ) (tag late : Bool) :
    (scaled u b age tag late:ℚ) = Stage.price u b age tag late * den u b := by
  obtain ⟨h,_,hd,_⟩ := rateInfo hu hb
  have he := dvd_trans (by decide : 1024 ∣ 2048) hd
  have hp : (0:ℚ) < den u b := by exact_mod_cast h
  unfold scaled Stage.price startRate
  split_ifs <;> simp [Nat.cast_div hd (by positivity : (2048:ℚ) ≠ 0),
    Nat.cast_div he (by positivity : (1024:ℚ) ≠ 0),hp.ne'] <;> ring
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ} (o : Overlay b g)
def numerator (u : ℕ) (f : Frame g) :=
  ∏ j : f.Act, scaled u b (o.bin j.val) (o.tagAt j.val) (f.late j.val)
def addr (f : Frame g) := Fintype.card f.Early + 29 * Fintype.card f.Late
def place : ℕ := 2^720
theorem exactNum (hu : Width u) (hb : b < 11) (f : Frame g) :
    (numerator o u f : ℚ) = f.selection b u o * den u b ^ f.active.card := by
  simp only [numerator,Nat.cast_prod,scaledOk hu hb,prod_mul_distrib,prod_const,card_univ,
    Frame.Act,Fintype.card_coe,Frame.selection]
theorem sizeNum (hu : Width u) (hb : b < 11) (hq : Fintype.card H ≤ 28) :
    (∑ f : Frame g, numerator o u f) < place := by
  obtain ⟨_,h,_,hd⟩ := rateInfo hu hb
  have bound (f : Frame g) : numerator o u f ≤ (2^23)^28 := by
    refine le_trans (b:=∏ _ : f.Act, (2^23:ℕ)) ?_ ?_
    · refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro i _
      unfold scaled
      split_ifs <;> first | exact le_trans (Nat.div_le_self _ _) h | omega
    · rw [prod_const,card_univ]
      exact Nat.pow_le_pow_right (by decide) ((Fintype.card_subtype_le _).trans hq)
  have card : Fintype.card (Frame g) ≤ 3^28 := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fun,Fintype.card_option,Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) hq
  refine lt_of_le_of_lt (sum_le_sum (fun f _ => bound f)) ?_
  rw [sum_const,card_univ,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ card).trans_lt (by decide +kernel)
#print axioms sizeNum
end
end Short2755.Primary.RootGame.Alias29.Reentry
