import Uniform2754OrdinaryHistoryFirst
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Second
open Contacts Contacts.Wave Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H] {p : Tapes H} {f : FrameOf}
    {t w : ℕ} {a : H}

def pts (f : FrameOf) (p : Tapes H) (t w : ℕ) (a : H) :=
  (allot f p t 10 w a).card - 2

theorem caps (ht : 29 ≤ t) (he : t ≤ 36) :
    residual 28 cap28 t 10 512 ≤ 63 ∧ residual 28 cap28 t 10 768 ≤ 112 := by
  interval_cases t <;> decide +kernel

omit [DecidableEq H] in
theorem witness (b : 0 < pts f p t w a) :
    ∃ i ≤ 8, ∃ x, f.marker p t i x a ∧
      pts f p t w a = Wave.amount w 10 i x - 2 ∧ ∃ y : ℤ, y < w ∧ FrameOf.covers i x 10 y := by
  unfold pts at *
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.zero_lt_of_lt (Nat.sub_pos_iff_lt.mp b))
  obtain ⟨u,i,l,x,m,c⟩ := mem_filter.mp hy
  rw [Wave.amountEq m l le_rfl] at b ⊢
  have hi : i ≤ 8 := by
    have g := widthLimit w 10 i x l
    by_contra bad
    rw [show 10-i=1 by omega] at g
    omega
  exact ⟨i,hi,x,m,rfl,y,(mem_Ico.mp u).2,c⟩

omit [DecidableEq H] in
theorem small (no : ¬∃ a, f.marker p t 0 0 a) (b : 0 < pts f p t 512 a) :
    pts f p t 512 a ≤ 254 ∧ ∃ i ≤ 8, ∃ x, f.marker p t i x a ∧ x < size i ∧
      pts f p t 512 a = Wave.amount 512 10 i x - 2 := by
  obtain ⟨i,l,x,m,e,y,h,c⟩ := witness b
  have z := c.1
  have r : x ≤ size i / 2 := by
    by_contra bad
    have d := Int.mul_le_mul_of_nonneg_right (show size i ≤ 2*x-1 by omega)
      (show 0 ≤ size (10-i-1) by have := size_pos (10-i-1);omega)
    have g := FrameOf.depthProduct (show i<10 by omega)
    rw [Int.mul_assoc] at g
    change 1024 = _ at g
    omega
  refine ⟨?_,i,l,x,m,by have := size_pos i; omega,e⟩
  have l0 := m.1
  by_cases h0 : i=0
  · subst i
    change x ≤ 1/2 at r
    exact (no ⟨a,by rwa [show x=0 by omega] at m⟩).elim
  by_cases h1 : i=1
  · subst i
    change x ≤ 2/2 at r
    interval_cases x <;> rw [e] <;> decide
  have g := (widthLimit 512 10 i x (by omega)).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 10-i ≤ 8 by omega))
  omega

omit [DecidableEq H] in
theorem wide (yes : ∃ a, f.marker p t 0 0 a)
    (bad : ¬∀ b, ∃ j, Pair (p.pos j t) (step f.site b)) (b : 0 < pts f p t 768 a) :
    pts f p t 768 a ≤ 510 ∧ ∃ i ≤ 8, ∃ x, f.marker p t i x a ∧ x < size i ∧
      pts f p t 768 a = Wave.amount 768 10 i x - 2 := by
  obtain ⟨i,l,x,m,e,y,h,c⟩ := witness b
  have lo := m.1
  have hi := m.2.1
  by_cases h0 : i=0
  · subst i
    have ne : x ≠ size 0 := by
      intro eq
      subst x
      exact bad (FrameOf.bothEdges yes.choose_spec m)
    change x ≤ 1 at hi
    change x ≠ 1 at ne
    have : x=0 := by omega
    subst x
    exact ⟨by rw [e]; decide,0,l,0,m,by decide,e⟩
  have g := (widthLimit 768 10 i x (by omega)).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 10-i ≤ 9 by omega))
  refine ⟨by omega,i,l,x,m,?_,e⟩
  by_contra bad'
  have eq : x = size i := by omega
  have z := c.1
  rw [eq,sub_mul,one_mul,←FrameOf.depthProduct (by omega : i < 10)] at z
  have v : size (10-i-1) ≤ 256 :=
    by unfold size; exact pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show 10-i-1 ≤ 8 by omega)
  change 1024 - _ ≤ _ at z
  omega

theorem two (j : Joined p (46-t) t f.site) (v : ¬Visited p t f.site)
    (bad : ¬∀ b, ∃ a, Pair (p.pos a t) (step f.site b))
    (ht : 29 ≤ t) (he : t ≤ 36) (hq : Fintype.card H ≤ 28) :
    ∃ w ∈ ({512,768} : Finset ℕ), (∀ a : H, 90 ≤ ∑ b ∈ univ.erase a, pts f p t w b) ∧
      ∀ a, 0 < pts f p t w a → ∃ i ≤ 8, ∃ x, f.marker p t i x a ∧ x < size i ∧
        pts f p t w a = Wave.amount w 10 i x - 2 := by
  obtain ⟨lo,hi⟩ := caps ht he
  by_cases mark : ∃ a, f.marker p t 0 0 a
  · refine ⟨768,by simp,?_,fun _ b => (wide mark bad b).2⟩
    intro a
    have q : 768-residual 28 cap28 t 10 768-28*2 ≤ ∑ b, pts f p t 768 b :=
      excess j v (by omega) (by omega) (by decide) (by decide) hq valid28 2
    rw [← add_sum_erase _ _ (mem_univ a)] at q
    by_cases b : 0 < pts f p t 768 a
    · have := (wide mark bad b).1; omega
    omega
  refine ⟨512,by simp,?_,fun _ b => (small mark b).2⟩
  intro a
  have q : 512-residual 28 cap28 t 10 512-28*2 ≤ ∑ b, pts f p t 512 b :=
    excess j v (by omega) (by omega) (by decide) (by decide) hq valid28 2
  rw [← add_sum_erase _ _ (mem_univ a)] at q
  by_cases b : 0 < pts f p t 512 a
  · have := (small mark b).1; omega
  omega
#print axioms two
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Second
