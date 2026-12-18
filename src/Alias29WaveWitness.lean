import Alias29WaveGreedy
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
variable {H : Type} [Fintype H] [DecidableEq H] {p : Tapes H} {f : FrameOf} {q z t J : ℕ}
def threshold (q z t J : ℕ) := 512-residual q z t 10 512-q*2^(9-J)
def score (f : FrameOf) (p : Tapes H) (t J : ℕ) (a : H) :=
  (allot f p t 10 512 a).card - 2^(9-J)
theorem chosen {a : H} (pos : 0 < score f p t J a) :
    ∃ i ≤ J, ∃ x, f.marker p t i x a ∧ i<10 ∧
      score f p t J a = amount 512 10 i x - 2^(9-J) ∧ x ≤ size i / 2 := by
  unfold score at *
  have e : 0 < (allot f p t 10 512 a).card := Nat.zero_lt_of_lt (Nat.sub_pos_iff_lt.mp pos)
  obtain ⟨y,hy⟩ := card_pos.mp e
  obtain ⟨u,i,l,x,m,c⟩ := mem_filter.mp hy
  rw [amountEq m l (by decide)] at pos ⊢
  have h := widthLimit 512 10 i x l
  have b : i ≤ J := by
    by_contra bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 10-i ≤ 9-J by omega)
    omega
  refine ⟨i,b,x,m,l,rfl,?_⟩
  have k := (mem_Ico.mp u).2
  change y < 512 at k
  have r := c.1
  by_contra bad
  have d := Int.mul_le_mul_of_nonneg_right (show size i ≤ 2*x-1 by omega)
    (show 0 ≤ size (10-i-1) by have := size_pos (10-i-1);omega)
  have w := FrameOf.depthProduct l
  rw [Int.mul_assoc] at w
  change 1024 = _ at w
  omega
theorem outer (j : Joined p (46-t) t f.site) (v : ¬Visited p t f.site) (e : t ≤ 36)
    (hq : Fintype.card H ≤ q) (check : valid q z) (J : ℕ) :
    ∃ S, Selection (score f p t J) (threshold q z t J) S ∧
      ∀ a ∈ S, ∃ i ≤ J, ∃ x, f.marker p t i x a ∧ i<10 ∧
        score f p t J a = amount 512 10 i x - 2^(9-J) ∧ x ≤ size i / 2 := by
  have p' := excess (h:=10) (w:=512) j v (by omega) (by omega) (by decide) (by decide) hq check (2^(9-J))
  obtain ⟨S,u⟩ := select (f:=score f p t J) p'
  refine ⟨S,u,?_⟩
  intro a ha
  have a' := u.paid
  have b := u.trim a ha
  exact chosen (by omega)
#print axioms outer
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave
