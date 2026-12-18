import Uniform2754HighSourceOrbitLast
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset
open scoped Classical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 1900000

def cone (D : ℕ) (u : ℤ) := (0 ≤ u ∧ u < D) ∨ (1024 ≤ u ∧ u ≤ 1024+D)

theorem smallGap (lo : ℤ) (N C D : ℕ)
    (sep : (D:ℤ) ≤ lo ∨ lo+N ≤ 0)
    (left : (D:ℤ) - C ≤ lo) (right : lo+N ≤ C)
    (tiny : C≤1024) {u : ℤ} (p : cone D u)
    (j : ℕ) (small : j<N) : ¬Geometry.same (lo+j) u := by
  unfold Geometry.same
  unfold cone at p
  omega

theorem interval (lo : ℤ) (N C D : ℕ) (s : ℕ) (pow : C=2^s)
    (le : N≤C) (sep : (D:ℤ) ≤ lo ∨ lo+N ≤ 0)
    (left : (D:ℤ) - C ≤ lo) (right : lo+N ≤ C) {u : ℤ} (p : cone D u) :
    ((range N).filter fun (j : ℕ) => Geometry.same (lo+j) u).card * 2048 ≤ C := by
  by_cases small : s≤10
  · have tiny : C≤1024 := pow.le.trans (Nat.pow_le_pow_right (by decide) small)
    have z : ((range N).filter fun (j : ℕ) => Geometry.same (lo+j) u)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j m
      obtain ⟨h,q⟩ := mem_filter.mp m
      exact smallGap lo N C D sep left right tiny p j (mem_range.mp h) q
    rw [z]; simp
  have d : C = 2^(s-11)*2048 := by
    rw [pow,show (2048:ℕ)=2^11 by decide,←pow_add,Nat.sub_add_cancel (by omega)]
  have b : ((range N).filter fun (j : ℕ) => Geometry.same (lo+j) u).card ≤ (range (2^(s-11))).card := by
    apply card_le_card_of_injOn (fun j => j/2048)
    · intro j m
      have h := mem_range.mp (mem_filter.mp m).1
      apply mem_range.mpr
      change j/2048 < 2^(s-11)
      omega
    intro i mi j mj e
    have a := (mem_filter.mp mi).2
    have b := (mem_filter.mp mj).2
    unfold Geometry.same at *
    change i/2048=j/2048 at e
    omega
  rw [card_range] at b
  omega

theorem scaled (a : ℤ) (L B D : ℕ) (s : ℕ) (pow : L*D*B=2^s)
    (pos : 0<B) (sep : 1 ≤ a ∨ a+L ≤ 0)
    (left : 1 - (L:ℤ)*B ≤ a) (right : a+L ≤ (L:ℤ)*B)
    {u : ℤ} (p : cone D u) :
    ((range (L*D)).filter fun (j : ℕ) => Geometry.same (a*D+j) u).card * 2048 ≤ L*D*B := by
  apply interval (a*D) (L*D) _ D s pow (Nat.le_mul_of_pos_right _ pos) _ _ _ p
  · rcases sep with h|h
    · left
      simpa using mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (D:ℤ))
    right
    push_cast
    simpa [add_mul] using mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (D:ℤ))
  · push_cast
    simpa [sub_mul,mul_right_comm (L:ℤ) (B:ℤ) (D:ℤ)] using
      mul_le_mul_of_nonneg_right left (by positivity : 0 ≤ (D:ℤ))
  push_cast
  simpa [add_mul,mul_right_comm (L:ℤ) (B:ℤ) (D:ℤ)] using
    mul_le_mul_of_nonneg_right right (by positivity : 0 ≤ (D:ℤ))
#print axioms scaled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
