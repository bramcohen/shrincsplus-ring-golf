import Uniform2754IncompletePathWindow
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic.Discount
open _root_.Uniform2754.IncompleteCap
open _root_.Uniform2754.IncompletePhaseLoss
set_option maxHeartbeats 1400000
variable {q u : ℕ}

structure Heights (q u : ℕ) : Prop where
  last : bound u 0 = q
  first : bound u 1 = 2*q
  totalLE : ∀ n < 44, bound u (n+1+1) ≤ _root_.Uniform2754.IncompleteCap.total q (44-n)
  sweepLE : ∀ n < 44, bound u (n+1+1) ≤ sweepU q (44-n)

theorem terminalSpan (h : Heights q u) (w : ℕ) :
    window q u 1 w ≤ capD q 0 45 w := by
  rw [window,window,h.last,h.first,capD,Wd]
  by_cases z : w = 0
  · subst w
    simp
  by_cases hw : w ≤ 1024
  · have eq : (2*w+2049-1)/2049 = 1 := by omega
    rw [if_pos hw,eq,mul_one]
    omega
  have le := Nat.mul_le_mul_left q (show 2 ≤ (2*w+2049-1)/2049 by omega)
  omega

theorem spanBounds (h : Heights q u) (n : ℕ) (top : n ≤ 44) (w : ℕ) :
    window q u (n+1) w ≤ capD q n (45-n) w ∧
    window q u (n+1) w ≤ tightD q n (45-n) w ((levels q n).map Lvl.u) := by
  induction n generalizing w with
  | zero => exact ⟨terminalSpan h w,terminalSpan h w⟩
  | succ n ih =>
    obtain ⟨cap,tight⟩ := ih (by omega) (2*w)
    have a := h.totalLE n top
    have b := h.sweepLE n top
    unfold sweepU at b
    rw [show 45-(44-n)=n+1 by omega] at b
    have head : ((levels q (n+1)).map Lvl.u).headD 0 =
        ((levels q (n+1)).headD ⟨0,0,[]⟩).u := rfl
    have tail : ((levels q (n+1)).map Lvl.u).tail = (levels q n).map Lvl.u := rfl
    rw [←head] at b
    rw [window,show 45-(n+1)=44-n by omega,capD,tightD,head,tail,
      show 44-n+1=45-n by omega,Wd]
    have c : window q u (n+1+1) w ≤ _root_.Uniform2754.IncompleteCap.cap q (44-n) w := by
      unfold _root_.Uniform2754.IncompleteCap.cap
      rw [show 45-(44-n)=n+1 by omega,window,capD,Wd,show 44-n+1=45-n by omega]
      split_ifs <;> simp only [le_min_iff] <;> omega
    rw [window] at c
    by_cases hw : w ≤ 1024
    · have hw' : 2*w ≤ 2049 := by omega
      rw [if_pos hw] at c
      simp only [if_pos hw,if_pos hw']
      constructor
      · simp only [le_min_iff]
        omega
      exact le_min (le_min c ((min_le_of_right_le (min_le_of_left_le b))))
        (min_le_of_right_le (min_le_of_right_le (by omega)))
    · have hw' : ¬2*w ≤ 2049 := by omega
      rw [if_neg hw] at c
      simp only [if_neg hw,if_neg hw']
      constructor
      · simp only [le_min_iff]
        omega
      exact le_min c (min_le_of_right_le (min_le_of_left_le b))

#print axioms spanBounds
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic.Discount
