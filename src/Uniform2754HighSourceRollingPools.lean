import Uniform2754HighSourceRolling
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open Finset
noncomputable section
set_option maxHeartbeats 2600000

def weight (b c d j r s : ℕ) :=
  ((j+(r+s)).factorial:ℚ) * b.choose j * c.choose r * d.choose s * (1/3:ℚ)^s

def phi (c d l : ℕ) :=
  ∑ r ∈ range (c+1),∑ s ∈ range (d+1),if r+s=l then
    (c.choose r:ℚ) * d.choose s * (1/3:ℚ)^s else 0

def reuse (b c d j l : ℕ) := ((j+l).factorial:ℚ) * b.choose j * phi c d l

theorem weights {X : Type} (B C D : Finset X) (j r s : ℕ) :
    (∑ b ∈ B.powersetCard j,∑ c ∈ C.powersetCard r,∑ d ∈ D.powersetCard s,
      ((b.card+(c.card+d.card)).factorial:ℚ) * (1/3:ℚ)^d.card) =
    weight B.card C.card D.card j r s := by
  calc
    _ = ∑ _b ∈ B.powersetCard j,∑ _c ∈ C.powersetCard r,∑ _d ∈ D.powersetCard s,
          ((j+(r+s)).factorial:ℚ)*(1/3:ℚ)^s := by
      refine sum_congr rfl (fun b hb => sum_congr rfl (fun c hc => sum_congr rfl (fun d hd => ?_)))
      rw [(mem_powersetCard.mp hb).2,(mem_powersetCard.mp hc).2,(mem_powersetCard.mp hd).2]
    _ = _ := by simp only [sum_const,card_powersetCard,nsmul_eq_mul,weight];ring

theorem splitFee (b c d j l : ℕ) :
    reuse b c d j l = ∑ r ∈ range (c+1),∑ s ∈ range (d+1),
      if r+s=l then weight b c d j r s else 0 := by
  unfold reuse phi
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  by_cases e : r+s=l
  · rw [if_pos e,if_pos e,weight,e];ring
  simp only [if_neg e,mul_zero]

theorem positive (b c d j l : ℕ) : 0≤reuse b c d j l := by
  rw [splitFee]
  exact sum_nonneg fun r _ => sum_nonneg fun s _ => by unfold weight;split <;> positivity

theorem merged (b c d j : ℕ) (F : ℕ → ℚ) :
    ∑ l ∈ range (c+d+1), reuse b c d j l * F l =
      ∑ r ∈ range (c+1),∑ s ∈ range (d+1), weight b c d j r s * F (r+s) := by
  simp only [splitFee,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  have e : r+s ∈ range (c+d+1) := by simp only [mem_range] at *;omega
  simp [e,show r+s<c+d+1 from mem_range.mp e]
#print axioms weights
#print axioms merged
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
