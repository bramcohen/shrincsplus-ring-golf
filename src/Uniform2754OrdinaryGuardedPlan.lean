import Uniform2754OrdinaryGuarded
import Uniform2754OrdinaryShiftPlan
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Second
open Contacts Finset Partial Partial.Flex Partial.Flex.Wide.History2754
open Partial.Flex.Full2754.Positive
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {H : Type} [Fintype H] [DecidableEq H] {a : H → Path} {w : Path}
    {q z : ℕ} {d : Fin 4}


theorem levelTable : ∀ j < 9, 1 ≤ j → ∀ x < (2^j : ℕ),
    Wave.amount 512 10 j x - 2 ∈ levels ∧ fee j x - 2 ∈ levels := by
  decide +kernel

theorem supported {j : ℕ} {x : ℤ} (l : 1 ≤ j) (u : j ≤ 8)
    (xl : 0 ≤ x) (xu : x < size j) :
    Wave.amount 512 10 j x - 2 ∈ levels ∧ fee j x - 2 ∈ levels := by
  have k : x.toNat < 2^j := by
    have e : ((2^j : ℕ) : ℤ) = size j := by simp [size]
    omega
  simpa only [Int.toNat_of_nonneg xl] using levelTable j (by omega) l x.toNat k

theorem guardedPlan (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (e : possible a w d) (rule : ℕ → ℕ → Move) (depth : ℕ) :
    let i := 28+d.val
    (∃ s : H → ℕ, 1 ≤ guarded rule s depth 254 univ (need q z (i+1) 512) ∧
      ∀ b, 0 < s b → ∃ j, 1 ≤ j ∧ j ≤ 8 ∧ ∃ x, markAt (a b) w i j x ∧
        x < size j ∧ s b = Wave.amount 512 10 j x - 2) ∨
    (∃ r, markAt (a r) w i 0 0 ∧ ∃ s : H → ℕ,
      1 ≤ guarded rule s depth 254 (univ.erase r)
        (256-Wave.window q z (36-(i+1)) 256-q*2) ∧
      ∀ b, 0 < s b → ∃ j, 1 ≤ j ∧ j ≤ 8 ∧ stripHit (a b) w i j (s b)) := by
  rcases obtainRoster hq v e with ⟨s,pay,m⟩|⟨r,m,s,pay,h⟩
  · have ok : ∀ b, s b ∈ levels := by
      intro b
      by_cases hb : 0 < s b
      · obtain ⟨j,l,u,x,hit,bx,eq⟩ := m b hb
        rw [eq]
        exact (supported l u hit.1 bx).1
      rw [show s b = 0 by omega]
      decide
    refine Or.inl ⟨s,(guardedPaid rule s ok depth 254 _ _).2 pay ?_,m⟩
    intro b _
    by_cases hb : 0 < s b
    · obtain ⟨j,l,u,x,hit,bx,eq⟩ := m b hb
      rw [eq]
      exact nearCap l u hit.1 bx
    omega
  have ok : ∀ b, s b ∈ levels := by
    intro b
    by_cases hb : 0 < s b
    · obtain ⟨j,l,u,x,_,xl,xu,eq⟩ := (h b hb).2
      rw [eq]
      exact (supported l u xl.le xu).2
    rw [show s b = 0 by omega]
    decide
  have zero : s r = 0 := Nat.eq_zero_of_not_pos fun hr => (h r hr).1 rfl
  rw [←add_sum_erase _ _ (mem_univ r),zero,zero_add] at pay
  refine Or.inr ⟨r,m,s,(guardedPaid rule s ok depth 254 _ _).2 pay ?_,?_⟩
  · intro b _
    by_cases hb : 0 < s b
    · obtain ⟨j,_,_,x,_,_,_,eq⟩ := (h b hb).2
      exact eq.le.trans (farCap j x)
    omega
  intro b hb
  obtain ⟨j,l,u,x,t,xl,xu,eq⟩ := (h b hb).2
  exact ⟨j,l,u,x,xl,xu,t,eq.symm⟩
#print axioms guardedPlan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Second
