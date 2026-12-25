import Uniform2752TopKey

/-! Section 3.3. Charge an exceptional HT3 scan in the keygen
exponential moment. At each site the fresh coordinates are those
of `Draw`. Different sites need not be independent. -/

namespace Uniform2752.Top
open ShrincsGolf Alias29.Contest ShrincsGolfCandidate.Match Finset
open scoped BigOperators Classical
set_option autoImplicit false

variable {Ω : Type} {i : Site}

private def tie {k N : Nat} (f : Fin k → Fin N) : Prop :=
  ∃ p ∈ (univ : Finset (Fin k)).offDiag, f p.1 = f p.2

private theorem tie_le {k N : Nat} (hk : k ≤ 2^15) (hn : 2^119 ≤ N) :
    pr (@tie k N) ≤ 1/2^89 := by
  have n : 0 < N := by omega
  have : Nonempty (Fin N) := ⟨⟨0,n⟩⟩
  refine le_trans (pr_exists _ _ (1/2^119) ?_) ?_
  · intro p hp
    have ne := (mem_offDiag.mp hp).2.2
    have h := pr_coord p.1 (fun f : Fin k → Fin N => f p.2) (fun _ => True)
      (fun f v => by simp [Function.update_of_ne ne.symm]) (fun _ _ => Iff.rfl)
    simp only [and_true, Fintype.card_fin] at h
    rw [h]
    exact div_le_div₀ (by norm_num) (pr_le_one _) (by positivity) (by exact_mod_cast hn)
  · have a : #(univ : Finset (Fin k)).offDiag ≤ 2^30 := by
      rw [offDiag_card, card_univ, Fintype.card_fin]
      have prod := Nat.mul_le_mul hk hk
      exact (Nat.sub_le _ _).trans prod
    exact (mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr a) (by positivity)).trans
      (by norm_num)

/-- A repeated full value at two different positions in a site's
draws. Equal residues alone do not count. -/
def Draw.tied (x : Draw Ω i) (ω : Ω) : Prop :=
  let (p, tape) := x.split ω
  tie (fun j => tape (x.loc p j))

variable [Fintype Ω]

theorem Draw.tied_le (x : Draw Ω i) : pr x.tied ≤ 1/2^89 := by
  let _ := x.finite
  have := x.inhabited
  have hn : 0 < x.N := lt_of_lt_of_le (by decide) x.wide
  have : Nonempty (Fin x.N) := ⟨⟨0, hn⟩⟩
  rw [← pr_equiv x.split.symm]
  apply pr_prod_le
  intro p
  simp only [tied, Equiv.apply_symm_apply]
  rw [pull (x.loc p) tie]
  exact tie_le (x.maximum.trans (schedule i).2.1) x.wide

variable (x : ∀ i : Site, Draw Ω i)

def Exceptional (ω : Ω) : Prop := (∃ i, (x i).short ω) ∨ ∃ i, (x i).tied ω

theorem exceptional_le : pr (Exceptional x) ≤ 717/2^142 + 411/2^89 := by
  refine (pr_or _ _).trans (add_le_add (root_paid x) ?_)
  have h := pr_exists univ (fun i => (x i).tied) (1/2^89) (fun i _ => (x i).tied_le)
  simpa [Site, div_eq_mul_inv] using h

/-- Two passes over both child lists at every join. Charging at most
this many blocks on the exceptional path requires a cost comparison.
The bound on the number of fresh addresses alone does not imply it. -/
def twoPass := ∑ i : Site, 4 * (spec i).child

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem twoPass_eq : twoPass = 119140 := by decide +kernel

theorem twoPass_price : blockRate BUDGET_KEYGEN ^ twoPass ≤ (2 : ℝ)^5 := by
  rw [twoPass_eq, blockRate, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [BUDGET_KEYGEN])

/-- Mask the lazy price on excluded draws as in the good-tree moment
in Alias29PortAll. This is an unconditional average with a zero term,
not an average after conditioning on success. -/
noncomputable def lazyPrice (good : Ω → Prop) (early : Ω → Nat) : ℝ :=
  𝔼 ω, if good ω then blockRate BUDGET_KEYGEN ^ early ω else 0

/-- The exception costs at most one numerator unit at scale 2^64.
An empty root with a delivery witness is covered by `empty_short`.
Other ways of leaving the lazy path need their own justification. -/
theorem charge (actual early : Ω → Nat) (good : Ω → Prop)
    (usual : ∀ ω, good ω → actual ω ≤ early ω)
    (rare : ∀ ω, ¬ good ω → Exceptional x ω)
    (cap : ∀ ω, ¬ good ω → actual ω ≤ twoPass) :
    (𝔼 ω, blockRate BUDGET_KEYGEN ^ actual ω) ≤ lazyPrice good early + 1/2^64 := by
  have extra : pr (Exceptional x) * (2 : ℝ)^5 ≤ 1/2^64 :=
    (mul_le_mul_of_nonneg_right (exceptional_le x) (by positivity)).trans (by norm_num)
  refine le_trans ?_ (add_le_add le_rfl extra)
  rw [lazyPrice, pr, expect_mul, ← expect_add_distrib]
  refine ex_le_ex fun ω => ?_
  by_cases h : good ω
  · rw [if_pos h]
    exact (pow_le_pow_right₀ (blockRate_one _) (usual ω h)).trans
      (le_add_of_nonneg_right (by split_ifs <;> norm_num))
  · rw [if_neg h, if_pos (rare ω h), zero_add, one_mul]
    exact (pow_le_pow_right₀ (blockRate_one _) (cap ω h)).trans twoPass_price

#print axioms exceptional_le
#print axioms twoPass_eq
#print axioms charge
end Uniform2752.Top
