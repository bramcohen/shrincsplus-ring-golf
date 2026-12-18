import Uniform2754OutsideTripleExceptionPin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 18000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket}
  {i : Fin n} {W : Bucket n → ℚ} {Q c : ℚ}

def clamp (i : Fin n) (x : Ticket) (W : Bucket n → ℚ) (a : Bucket n) :=
  if a i = x then W a else 0

theorem clampRate (rate : ExceptRates k t r W i Q) (x : Ticket) :
    ExceptRates k t r (clamp i x W) i Q := by
  intro e tok
  obtain ⟨p,nn,hp,loc⟩ := rate e tok
  refine ⟨p,nn,hp,?_⟩
  intro j ne a
  simp only [clamp,update_of_ne ne.symm]
  by_cases eq : a i = x
  · simp only [if_pos eq]
    exact loc j ne a
  simp only [if_neg eq,ite_self,sum_const_zero,mul_zero,le_refl]

theorem clampSum (W : Bucket n → ℚ) (i : Fin n) (P : Ticket → Prop) (A : Bucket n → Prop) :
    mass W (fun a => A a ∧ P (a i)) =
      ∑ x : Ticket, if P x then mass (clamp i x W) A else 0 := by
  unfold mass
  have swap (x : Ticket) :
      (if P x then ∑ a, if A a then clamp i x W a else 0 else 0) =
      ∑ a, if P x then (if A a then clamp i x W a else 0) else 0 := by
    by_cases h : P x <;> simp only [h,if_true,if_false,sum_const_zero]
  simp_rw [swap]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single (a i)]
  · by_cases h : P (a i) <;> simp [h,clamp]
  · intro x _ ne
    simp [clamp,ne.symm]
  simp

def NearCap (k : Fin 3) (t : ℕ) (r : Ticket) (i : Fin n) (Q c : ℚ) :=
  ∀ {x : Ticket} {U : Bucket n → ℚ}, (∀ a, 0 ≤ U a) → Fixed U i x →
    ExceptRates k t r U i Q → ClassAt k t r true x → t < 44 → n ≤ 28 →
    mass U (fun a => repair t k n a r) ≤ c * ∑ a,U a

theorem aliasPrice (nn : ∀ a, 0 ≤ W a) (rate : ExceptRates k t r W i Q)
    (cap : NearCap k t r i Q c) (hq : Q ≤ 30) (hc : 1144/1000000 ≤ c)
    (ht : t < 44) (hn : n ≤ 28)
    (P : Ticket → Prop) (ali : ∀ x, P x →
      AliasSite ((Event.path k x).site (t+1)) ((Event.path k r).site (t+1))) :
    mass W (fun a => repair t k n a r ∧ P (a i)) ≤ c * mass W (fun a => P (a i)) := by
  have h : mass W (fun a => P (a i)) = mass W (fun a => True ∧ P (a i)) := by simp
  rw [h,clampSum,clampSum,mul_sum]
  apply sum_le_sum
  intro x _
  split
  · rename_i ok
    have pos (a : Bucket n) : 0 ≤ clamp i x W a := ite_nonneg (nn _) le_rfl
    have pin : Fixed (clamp i x W) i x := fun a ne => if_neg ne
    have z : mass (clamp i x W) (fun _ => True) = ∑ a,clamp i x W a := by simp [mass]
    rw [z]
    rcases classify (ali x ok) with left|right
    · exact cap pos pin (clampRate rate x) left ht hn
    exact (pinFar pos pin (raiseExcept (clampRate rate x) hq) right ht hn).trans
      (mul_le_mul_of_nonneg_right hc (sum_nonneg (fun _ _ => pos _)))
  rw [mul_zero]

theorem offerPrice (nn : ∀ a, 0 ≤ W a) (rate : ExceptRates k t r W i Q)
    (cap : NearCap k t r i Q c) (hq : Q ≤ 30) (hc : 1144/1000000 ≤ c)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r ∧ Used (Event.tapes k a) (Event.path k r) (t+1) i) ≤
      c * mass W (fun a => Used (Event.tapes k a) (Event.path k r) (t+1) i) := by
  let P (x : Ticket) := Used (Event.tapes k (fun _ : Fin n => x)) (Event.path k r) (t+1) i
  exact aliasPrice nn rate cap hq hc ht hn P (fun x h => usedAlias _ _ h)

theorem cap30 : NearCap k t r i 30 (24274/1000000) :=
  fun nn pin rate paid ht hn => pinNear nn pin rate paid ht hn

#print axioms offerPrice
#print axioms cap30
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
