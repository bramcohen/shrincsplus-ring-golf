import RootDistinctTape
namespace Short2755.Primary.RootGame.Distinct.Reweighted
open Windows RateAudit Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
noncomputable section

def slots (t : Fin 3) : ℚ := (if t = 0 then 745 else if t = 1 then 820 else 828)/29
def rate (w : ℚ) (t : Fin 3) := slots t / w
theorem slotPos (t : Fin 3) : 0 ≤ slots t := by fin_cases t <;> decide +kernel

theorem control {w : ℚ} (wl : Zm ≤ w) (wu : w ≤ Z) (t : Fin 3) :
    Safe (rate w t) ∧ rate Z t ≤ rate w t ∧ rate w t ≤ rho*rate Z t ∧
    (1-loss)*(1-rate Z t) ≤ 1-rate w t := by
  have hz : (0:ℚ) < Zm := by decide +kernel
  have lb : rate Z t ≤ rate w t :=
    div_le_div_of_nonneg_left (slotPos t) (hz.trans_le wl) wu
  have ub : rate w t ≤ rate Zm t :=
    div_le_div_of_nonneg_left (slotPos t) hz wl
  have exacts : 0 ≤ rate Z t ∧ rate Zm t ≤ 1/2 ∧ 1 ≤ gam*(1-rate Zm t) ∧
      rate Zm t ≤ rho*rate Z t ∧ (1-loss)*(1-rate Z t) ≤ 1-rate Zm t := by
    fin_cases t <;> decide +kernel
  obtain ⟨e,h,a,b,c⟩ := exacts
  have tg : 0 ≤ gam := by decide +kernel
  exact ⟨⟨e.trans lb,ub.trans h,a.trans (mul_le_mul_of_nonneg_left (by linarith) tg)⟩,
    lb,ub.trans b,by linarith⟩

theorem cell {n : ℕ} (hn : n ≤ 1200000000000) {w : ℚ} (wl : Zm ≤ w)
    (wu : w ≤ Z) (t : Fin 3) (c : ℕ)
    (lo : npos t ≤ c + missing t) (hi : c ≤ npos t)
    (f : ℕ → ℚ) (hf : Good f) :
    lower*((npos t:ℚ)*single (rate Z t) f n 0) ≤ c*single (rate w t) f n 0 ∧
    c*single (rate w t) f n 0 ≤ upper*((npos t:ℚ)*single (rate Z t) f n 0) := by
  obtain ⟨hq,a,b,d⟩ := control wl wu t
  have hp := (control (w:=(Z:ℚ)) (by decide +kernel) le_rfl t).1
  have nn := pos hp hf n 0
  have nc : (0:ℚ) ≤ npos t := by positivity
  constructor
  · have e : (9997:ℚ)/10000 ≤ 1-n*loss := by
      have eq : (n:ℚ) ≤ 1200000000000 := by exact_mod_cast hn
      unfold loss; linarith
    have y := (mul_le_mul_of_nonneg_right e nn).trans (decrease hp hq hf a d n 0 hn)
    have z := mul_le_mul (retained t c lo) y (mul_nonneg (by norm_num) nn) (by positivity)
    unfold lower
    linarith only [z,mul_nonneg nc nn]
  · have y := increase hp hq hf a b n 0
    rw [pow_zero,one_mul] at y
    have z := mul_le_mul (show (c:ℚ) ≤ npos t by exact_mod_cast hi)
      (y.trans (mul_le_mul_of_nonneg_right (by decide +kernel : rho^28 ≤ upper) nn))
      (pos hq hf _ _) nc
    exact z.trans_eq (by ring)

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]

theorem group (tier : J → Fin 3) (s : K → Finset J) (f : Fin 3 → ℕ → ℚ)
    (n : ℕ) (w : K → ℚ) (k : K) :
    total n (fun k j => rate (w k) (tier j)) (masked tier s f) k =
    ∑ t, (count tier (s k) t:ℚ)*single (rate (w k) t) (f t) n 0 := by
  have e (t : Fin 3) : (count tier (s k) t:ℚ)*single (rate (w k) t) (f t) n 0 =
      ∑ j ∈ s k, if tier j = t then single (rate (w k) t) (f t) n 0 else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [sum_congr (s₁:=univ) rfl (fun t _ => e t),sum_comm]
  unfold total
  rw [←sum_subset (subset_univ (s k)) (by
    intro j _ h
    simp [masked,h,empty])]
  apply sum_congr rfl
  intro j hj
  simp [masked,hj]

theorem rows (μ : Law I) (ν : Law K) (v : J → I → ℚ) (r : Row) (hr : r ∈ tightTable)
    (tier : J → Fin 3) (s : K → Finset J) (w : K → ℚ) (f : Fin 3 → ℕ → ℚ)
    (weights : ∀ k, Zm ≤ w k ∧ w k ≤ Z)
    (counts : ∀ k (t : Fin 3), npos t ≤ count tier (s k) t + missing t ∧ count tier (s k) t ≤ npos t)
    (hf : ∀ t, Good (f t))
    (marginal : μ.ev (sumAt v) = ν.ev (total (2^40+r.cap)
      (fun k j => rate (w k) (tier j)) (masked tier s f)))
    (binary : ∀ j l, j ≠ l → μ.ev (fun i => v j i * v l i) ≤
      ν.ev (fun k => joint (rate (w k) (tier j)) (rate (w k) (tier l))
        (masked tier s f k j) (masked tier s f k l) (2^40+r.cap) 0 0)) :
    pairs μ v ≤ (1+1/10^6)*(μ.ev (sumAt v))^2 := by
  refine pool μ ν v (2^40+r.cap) (fun k j => rate (w k) (tier j)) (masked tier s f)
    (fun k j => (control (weights k).1 (weights k).2 (tier j)).1) ?_ marginal binary
    (∑ t : Fin 3, (npos t:ℚ)*single (rate Z t) (f t) (2^40+r.cap) 0) ?_
  · intro k j
    by_cases hj : j ∈ s k
    · simpa [masked,hj] using hf (tier j)
    · exact ⟨fun i => by simp [masked,hj],fun i _ => by simp [masked,hj]⟩
  · intro k
    rw [group,mul_sum,mul_sum]
    have e (t : Fin 3) := cell (duration r hr) (weights k).1 (weights k).2 t _
      (counts k t).1 (counts k t).2 (f t) (hf t)
    exact ⟨sum_le_sum fun t _ => (e t).1,sum_le_sum fun t _ => (e t).2⟩
theorem tape (μ : Law I) (ν : Law K) (v : J → I → ℚ) (r : Row) (hr : r ∈ tightTable)
    (tier : J → Fin 3) (s : K → Finset J) (w : K → ℚ) (f : Fin 3 → ℕ → ℚ)
    (weights : ∀ k, Zm ≤ w k ∧ w k ≤ Z)
    (counts : ∀ k (t : Fin 3), npos t ≤ count tier (s k) t + missing t ∧ count tier (s k) t ≤ npos t)
    (hf : ∀ t, Good (f t)) (ρ : K → Law J)
    (live : ∀ k j, j ∈ s k → (ρ k).wt j = rate (w k) (tier j))
    (marginal : ∀ j, μ.ev (v j) = ν.ev fun k => roll (ρ k)
      (fun t => masked tier s f k j (t j)) (2^40+r.cap) (fun _ => 0))
    (binary : ∀ j l, j ≠ l → μ.ev (fun i => v j i * v l i) ≤
      ν.ev (fun k => roll (ρ k) (fun t => masked tier s f k j (t j)*masked tier s f k l (t l))
        (2^40+r.cap) (fun _ => 0))) :
    pairs μ v ≤ (1+1/10^6)*(μ.ev (sumAt v))^2 := by
  apply rows μ ν v r hr tier s w f weights counts hf
  · unfold sumAt total
    rw [interchange,interchange]
    refine sum_congr rfl fun j _ => (marginal j).trans ?_
    congr 1
    funext k
    rw [first]
    by_cases hj : j ∈ s k
    · rw [live k j hj]
    · simp [masked,hj,empty]
  · intro j l h
    refine (binary j l h).trans (mono ν fun k => ?_)
    rw [second _ _ _ h]
    by_cases hj : j ∈ s k
    · by_cases hl : l ∈ s k
      · rw [live k j hj,live k l hl]
      · simp [masked,hl,jointEmptyR]
    · simp [masked,hj,jointEmptyL]

#print axioms tape
end
end Short2755.Primary.RootGame.Distinct.Reweighted
