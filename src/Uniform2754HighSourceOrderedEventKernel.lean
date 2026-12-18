import Uniform2754HighSourceOrderedPinAssembly
import Uniform2754HighSourceConditional
/-!
The conditional kernel of a history process (amine-s1), the generic half of the Event instances.  DRAFT, UNTESTED (not built).  No `sorry`.  No Event content here.

For a finite sample space `A` (the tickets), a conditioning event `W`, history readouts `hist d : A → H` and a status / prefix readout of `H`, `CondData.step` is the `TrueStep` whose kernel is the
conditional probability `T d h h' = P(W, hist d = h, hist (d+1) = h') / P(W, hist d = h)`; on a history of mass zero it is the supplied default row `dflt` (the model row), so field equalities of a bound hold for every `h`.

* `prob_partition` : `∑_{h'} [c h'] P(E, g = h') = P(E, c (g))`.
* `CondData.m_pos` : on a history of positive mass, `m d h σ b = P(W, hist d = h, status of hist (d+1) = σ, bit d of hist (d+1) = b) / P(W, hist d = h)`.
* `CondData.m_zero` : on a history of mass zero, `m` is the default row's pushforward.
* `CondData.sum_m` / `CondData.mass_le` : the total pushforward mass is `∑_{h'} T ≤ 1`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
noncomputable section

theorem prob_eq_sum {A : Type} [Fintype A] (P : A → Prop) [DecidablePred P] :
    probability P = (∑ y : A, if P y then (1 : ℚ) else 0) / Fintype.card A := by
  have eg (x : A) : Masks.ind (P x) = if P x then (1 : ℚ) else 0 := by
    unfold Masks.ind
    by_cases hx : P x <;> simp [hx]
  simp only [probability, avg, eg]

theorem prob_congr {A : Type} [Fintype A] {P Q : A → Prop} (h : ∀ y, P y ↔ Q y) :
    probability P = probability Q := by
  have : P = Q := funext fun y => propext (h y)
  rw [this]

theorem prob_zero {A : Type} [Fintype A] (P : A → Prop) (h : ∀ y, ¬ P y) : probability P = 0 := by
  classical
  rw [prob_eq_sum]
  simp [h]

/-- Splitting a probability over the values of a map. -/
theorem prob_partition {A H : Type} [Fintype A] [Fintype H] [DecidableEq H] (E : A → Prop) (g : A → H)
    (c : H → Prop) [DecidablePred c] :
    ∑ h' : H, (if c h' then probability (fun y => E y ∧ g y = h') else 0) =
      probability (fun y => E y ∧ c (g y)) := by
  classical
  have hN : ∀ h' : H, (if c h' then probability (fun y => E y ∧ g y = h') else 0) =
      (∑ y : A, if c h' ∧ E y ∧ g y = h' then (1 : ℚ) else 0) / Fintype.card A := by
    intro h'
    by_cases hc : c h'
    · rw [if_pos hc, prob_eq_sum]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : E y ∧ g y = h' <;> simp [hc, hy]
    · rw [if_neg hc]
      simp [hc]
  simp_rw [hN]
  rw [← Finset.sum_div, prob_eq_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hE : E y
  · rw [Finset.sum_eq_single (g y)]
    · by_cases hc : c (g y) <;> simp [hE, hc]
    · intro h' _ hne
      have : ¬ g y = h' := fun e => hne e.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [hE]

/-- The data of a conditional history process. -/
structure CondData (A H : Type) [Fintype A] [Fintype H] where
  W : A → Prop
  hist : ℕ → A → H
  stat : H → St
  pre : H → Res
  dflt : Fin 4 → H → H → ℚ
  dflt_nonneg : ∀ d h h', 0 ≤ dflt d h h'
  dflt_pre : ∀ d h h', dflt d h h' ≠ 0 → pre h' = Function.update (pre h) d (pre h' d)
  dflt_sum : ∀ d h, ∑ h', dflt d h h' ≤ 1
  hist_pre : ∀ (d : Fin 4) (y : A),
    pre (hist (d.val + 1) y) = Function.update (pre (hist d.val y)) d (pre (hist (d.val + 1) y) d)

namespace CondData
variable {A H : Type} [Fintype A] [Fintype H] [DecidableEq H] (D : CondData A H)

/-- The mass of the conditioning event and the history. -/
def M (d : ℕ) (h : H) : ℚ := probability (fun y => D.W y ∧ D.hist d y = h)

def T (d : Fin 4) (h h' : H) : ℚ :=
  if D.M d.val h = 0 then D.dflt d h h' else
    probability (fun y => D.W y ∧ D.hist d.val y = h ∧ D.hist (d.val + 1) y = h') / D.M d.val h

theorem T_nonneg (d : Fin 4) (h h' : H) : 0 ≤ D.T d h h' := by
  unfold T
  split_ifs
  · exact D.dflt_nonneg d h h'
  · exact div_nonneg (probNN _) (probNN _)

theorem T_pre (d : Fin 4) (h h' : H) (hne : D.T d h h' ≠ 0) :
    D.pre h' = Function.update (D.pre h) d (D.pre h' d) := by
  unfold T at hne
  by_cases hM : D.M d.val h = 0
  · rw [if_pos hM] at hne
    exact D.dflt_pre d h h' hne
  · rw [if_neg hM] at hne
    have hp : probability (fun y => D.W y ∧ D.hist d.val y = h ∧ D.hist (d.val + 1) y = h') ≠ 0 := by
      intro e; apply hne; rw [e, zero_div]
    obtain ⟨y, hy⟩ : ∃ y, D.W y ∧ D.hist d.val y = h ∧ D.hist (d.val + 1) y = h' := by
      by_contra hcon
      push_neg at hcon
      exact hp (prob_zero _ fun y hy => hcon y hy.1 hy.2.1 hy.2.2)
    have := D.hist_pre d y
    rw [hy.2.1, hy.2.2] at this
    exact this

def step : TrueStep H where
  T := D.T
  stat := D.stat
  pre := D.pre
  nonneg := D.T_nonneg
  hpre := D.T_pre

theorem m_unfold (d : Fin 4) (h : H) (σ : St) (b : Bool) :
    D.step.m d h σ b = ∑ h', if D.stat h' = σ ∧ D.pre h' d = b then D.T d h h' else 0 := rfl

/-- On a history of positive mass: the pushforward mass is one probability over the conditional event. -/
theorem m_pos (d : Fin 4) (h : H) (hM : D.M d.val h ≠ 0) (σ : St) (b : Bool) :
    D.step.m d h σ b =
      probability (fun y => D.W y ∧ D.hist d.val y = h ∧ D.stat (D.hist (d.val + 1) y) = σ ∧
        D.pre (D.hist (d.val + 1) y) d = b) / D.M d.val h := by
  rw [m_unfold]
  have e1 : ∀ h' : H, (if D.stat h' = σ ∧ D.pre h' d = b then D.T d h h' else 0) =
      (if (D.stat h' = σ ∧ D.pre h' d = b) then
        probability (fun y => (D.W y ∧ D.hist d.val y = h) ∧ D.hist (d.val + 1) y = h') else 0) /
        D.M d.val h := by
    intro h'
    by_cases hc : D.stat h' = σ ∧ D.pre h' d = b
    · simp only [if_pos hc, T, if_neg hM]
      congr 1
      exact prob_congr fun y => by tauto
    · simp [hc]
  simp_rw [e1]
  rw [← Finset.sum_div,
    prob_partition (fun y => D.W y ∧ D.hist d.val y = h) (fun y => D.hist (d.val + 1) y)
      (fun h' => D.stat h' = σ ∧ D.pre h' d = b)]
  congr 1
  exact prob_congr fun y => by tauto

/-- On a history of mass zero: the default row's pushforward. -/
theorem m_zero (d : Fin 4) (h : H) (hM : D.M d.val h = 0) (σ : St) (b : Bool) :
    D.step.m d h σ b = ∑ h', if D.stat h' = σ ∧ D.pre h' d = b then D.dflt d h h' else 0 := by
  rw [m_unfold]
  refine Finset.sum_congr rfl fun h' _ => ?_
  simp [T, hM]

/-- The total pushforward mass is the total kernel mass. -/
theorem sum_m (d : Fin 4) (h : H) : ∑ σ : St, ∑ b : Bool, D.step.m d h σ b = ∑ h', D.T d h h' := by
  simp_rw [m_unfold]
  calc ∑ σ : St, ∑ b : Bool, ∑ h', (if D.stat h' = σ ∧ D.pre h' d = b then D.T d h h' else 0)
      = ∑ σ : St, ∑ h', ∑ b : Bool, (if D.stat h' = σ ∧ D.pre h' d = b then D.T d h h' else 0) :=
        Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    _ = ∑ h', ∑ σ : St, ∑ b : Bool, (if D.stat h' = σ ∧ D.pre h' d = b then D.T d h h' else 0) :=
        Finset.sum_comm
    _ = ∑ h', D.T d h h' := by
        refine Finset.sum_congr rfl fun h' _ => ?_
        rw [Finset.sum_eq_single (D.stat h')]
        · rw [Finset.sum_eq_single (D.pre h' d)]
          · simp
          · intro b' _ hb; simp [Ne.symm hb]
          · intro hh; exact absurd (Finset.mem_univ _) hh
        · intro σ _ hσ
          exact Finset.sum_eq_zero fun b' _ => by simp [Ne.symm hσ]
        · intro hh; exact absurd (Finset.mem_univ _) hh

theorem mass_le (d : Fin 4) (h : H) : ∑ σ : St, ∑ b : Bool, D.step.m d h σ b ≤ 1 := by
  rw [sum_m]
  by_cases hM : D.M d.val h = 0
  · have : ∑ h', D.T d h h' = ∑ h', D.dflt d h h' :=
      Finset.sum_congr rfl fun h' _ => by simp [T, hM]
    rw [this]
    exact D.dflt_sum d h
  · have : ∑ h', D.T d h h' = 1 := by
      have e1 : ∀ h' : H, D.T d h h' =
          (if True then probability (fun y => (D.W y ∧ D.hist d.val y = h) ∧ D.hist (d.val + 1) y = h') else 0) /
            D.M d.val h := by
        intro h'
        simp only [T, if_neg hM, if_true]
        congr 1
        exact prob_congr fun y => by tauto
      simp_rw [e1]
      rw [← Finset.sum_div,
        prob_partition (fun y => D.W y ∧ D.hist d.val y = h) (fun y => D.hist (d.val + 1) y) (fun _ => True)]
      have : probability (fun y => (D.W y ∧ D.hist d.val y = h) ∧ True) = D.M d.val h :=
        prob_congr fun y => by tauto
      rw [this, div_self hM]
    rw [this]

end CondData

#print axioms CondData.m_pos
#print axioms CondData.mass_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
