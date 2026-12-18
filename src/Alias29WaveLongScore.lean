import Alias29WaveOuterEleven
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000
variable {H : Type} {p : Tapes H} {f : FrameOf} {q z t J i : ℕ} {a : H} {x : ℤ}
theorem doubleArea (l : i<10) (x : ℤ) :
    amount 1024 11 i x = 2*amount 512 10 i x := by
  simp only [amount,show 11-i-1=10-i-1+1 by omega,size_succ,
    mul_left_comm (2*x+1) 2,mul_left_comm (2*x-1) 2]
  omega
theorem unitBound [Fintype H] (J : ℕ) (a : H) :
    (allot f p t 11 1024 a).card - 2*2^(9-J) ≤ 2*score f p t J a := by
  rcases (allot f p t 11 1024 a).eq_empty_or_nonempty with e|⟨y,hy⟩
  · simp [e]
  obtain ⟨u,i,l,x,m,c⟩ := mem_filter.mp hy
  have h := clipped l c (mem_Ico.mp u).2
  rw [amountEleven m l h]
  by_cases b : i<10
  · rw [doubleArea b,score,amountEq m b le_rfl]
    omega
  have g := widthLimit 1024 11 i x l
  rw [show 11-i=1 by omega,pow_one] at g
  have : 0 < (2:ℕ)^(9-J) := by positivity
  omega
def longGoal (q z t J : ℕ) :=
  512-(residual q z t 11 1024+1)/2-q*2^(9-J)
theorem longBound [Fintype H] (j : Joined p (46-t) t f.site) (v : ¬Visited p t f.site)
    (e : t ≤ 35) (hq : Fintype.card H ≤ q) (check : valid q z) (J : ℕ) :
    longGoal q z t J ≤ ∑ a,score f p t J a := by
  have h := excess (h:=11) (w:=1024) j v (by omega) (by omega) (by decide) (by decide)
    hq check (2*2^(9-J))
  have g := h.trans (sum_le_sum fun a _ => unitBound J a)
  rw [←mul_sum,mul_left_comm q 2] at g
  unfold longGoal
  omega
#print axioms longBound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave
