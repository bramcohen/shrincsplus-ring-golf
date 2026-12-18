import Alias29SelectReduced
import Alias29Rescale
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 5000
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ} (o : Overlay b g)
theorem readCoef (v a c : ℕ) :
    unpack place v (a+29*c) = _root_.Alias29.Integer.coef v a c := by
  rw [field,place,←pow_mul,_root_.Alias29.Integer.coef,Nat.shiftRight_eq_div_pow]
  rfl
def normalizedEntry (u b q : ℕ) (z : Count) (tag : ℕ → ℕ → Bool) (F : Next) (r a c : ℕ) :=
  let t := z.k+a+c
  let s := starts u b
  if t ≤ q ∧ ¬(s≥2 ∧ a>0 ∨ s=4 ∧ c>0) then
    (_root_.Alias29.Integer.coef (rawPoly u b q z) a c:ℚ) *
    blockFee b s q r z.k a c z tag F /
    ((16*(radix b:ℚ))^t * (den u b:ℚ)^(a+c))
  else 0
theorem normalizedAt (hu : Width u) (hb : b < 11) (hq : Fintype.card H ≤ 28)
    (tag : ℕ → ℕ → Bool) (F : Next) (r i : ℕ) (hi : i < 841) :
    (unpack place (selectCode u b (Fintype.card H) o.count place) i:ℚ) *
      blockEntry u b (Fintype.card H) o.count tag F r i =
    normalizedEntry u b (Fintype.card H) o.count tag F r (i%29) (i/29) := by
  rw [rawAt o hu hb hq i hi]
  have he : ∀ v, unpack place v i = _root_.Alias29.Integer.coef v (i%29) (i/29) :=
    fun v => by rw [←readCoef,Nat.mod_add_div]
  rw [he,Nat.cast_mul,Nat.cast_pow]
  unfold normalizedEntry blockEntry
  dsimp only
  by_cases ht : o.count.k+i%29+i/29 ≤ Fintype.card H
  · simp only [ht,if_true,true_and]
    split
    · have hd : (den u b:ℚ) ≠ 0 := by exact_mod_cast (rateInfo hu hb).1.ne'
      rw [add_assoc o.count.k, pow_add (den u b:ℚ)]
      field_simp
    · rename_i h
      have hs : starts u b ≤ 4 := by unfold starts; split_ifs <;> omega
      rw [blockedFee b _ _ _ _ hs (not_not.mp h) _ _ _ _ _ (ht.trans hq),zero_div,mul_zero]
  · simp [ht]
#print axioms normalizedAt
end
end Short2755.Primary.RootGame.Alias29.Reentry
