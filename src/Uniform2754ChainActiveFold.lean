import Uniform2754ChainActiveLinear
import Uniform2754ChainActiveHot
namespace Uniform2754.ChainActive
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 18000

def response (b n t l : ℕ) (prior : Kind → ℕ) (G : CountTable) (i : ℕ) (I : Integral) :=
  (∑ a ∈ range (n+(t+l)+1), ∑ c ∈ range (n+(t+l)+1-a), ∑ j ∈ range 13,
    recover (n+(t+l)) n I a c j *
      G (advance prior (destCounts (n+(t+l)) a c) t l) (lane i (t+l) j)) / denom b n (t+l)

theorem responseEq (b n t l : ℕ) (prior : Kind → ℕ) (G : CountTable) (i : ℕ)
    {I : Integral} {M : Matrix} (ok : Checked (n+(t+l)) n I M) :
    response b n t l prior G i I = bill b n t l prior G i M := by
  unfold response bill contract
  congr 1
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at ha hc hj
  rw [checkedValue ok a c (by omega) j hj]

variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {P : Finset H}

theorem linResponse (b n t l : ℕ) (prior : Kind → ℕ) (I : Profile → Integral)
    (d : Fin 4) (h : ∀ S a c j, Lin d (fun f => (I f S a c j:ℚ))) (G : CountTable) (i : ℕ) :
    Lin d (fun f => response b n t l prior G i (I f)) := by
  simp only [response,div_eq_mul_inv]
  apply linMul
  apply linSum;intro a _
  apply linSum;intro c _
  apply linSum;intro j _
  apply linMul
  exact linRecover d _ _ I h a c j

def Endpoints {n t : ℕ} (u b : ℕ) (s : H → Kind) (P : Finset H) (x : ↥P)
    (M : ℕ → Matrix) :=
  ∀ r, r=1 ∨ r=2 ∨ r=5 ∨ r=6 →
    Checked (n+(t+1)) n (roleGrid u b s P x (role r)) (M r)

#print axioms linResponse
end
end Uniform2754.ChainActive
