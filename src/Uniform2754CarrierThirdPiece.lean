import Uniform2754CarrierThirdMenu
import Uniform2754CarrierThirdGrid

/-! Restore each decoded diagonal charge to the common factorial and
power-of-three denominator before the bivariate coefficient test. -/
namespace Uniform2754.CarrierThird.Piece
open CarrierDerivative
noncomputable section

def test (L h B : ℕ) (rows : ℕ → List ThirdMenu) (u : Piece) :=
  let rs := rows u.a
  decide (u.a+u.x+u.j+u.y = h ∧ u.y ≤ L ∧
    ThirdMenu.run L u.j 1 u.x rs < B ∧
    ThirdMenu.run L u.j B u.x rs / B^(L-u.y) % B *
      (restore L u.y * 2^u.y) * 3^(h-u.j-u.y) = u.c)

def represents (L h : ℕ) (rows : ℕ → List ThirdMenu) (u : Piece) :=
  u.a+u.x+u.j+u.y = h ∧ u.y ≤ L ∧
    (u.c : ℚ) = L.factorial * 512^L * 3^(h-u.j-u.y) *
      ThirdMenu.cost L u.j u.x u.y (rows u.a)

theorem sound {L h B : ℕ} {rows : ℕ → List ThirdMenu} {u : Piece}
    (ok : u.test L h B rows = true) : u.represents L h rows := by
  obtain ⟨total,hy,guard,eq⟩ := of_decide_eq_true ok
  refine ⟨total,hy,?_⟩
  have scale : (2:ℚ)^(L-u.y) * 2^u.y = 2^L := by
    rw [← pow_add,Nat.sub_add_cancel hy]
  rw [← eq,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,ThirdMenu.read _ _ _ _ _ _ hy guard,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
    show (512:ℚ) = 256*2 by norm_num,mul_pow]
  rw [← mul_assoc (L.factorial : ℚ),← restore_unit L u.y hy,← scale]
  ring

theorem sound_list {L h B : ℕ} {rows : ℕ → List ThirdMenu} {us : List Piece}
    (ok : us.all (test L h B rows) = true) : ∀ u ∈ us, u.represents L h rows :=
  fun _ hu => sound (List.all_eq_true.mp ok _ hu)

#print axioms sound_list
end
end Uniform2754.CarrierThird.Piece
