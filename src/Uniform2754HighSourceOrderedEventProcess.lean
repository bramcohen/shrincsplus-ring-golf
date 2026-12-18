import Uniform2754HighSourceOrderedEventKernel
/-!
The true process against the model (amine-s1): the generic dominance of a conditional history process.  DRAFT, UNTESTED (not built).  No `sorry`.  No Event content.

The iterated coarse kernel `T` reproduces the one-step marginals of a history process, not its path probabilities, so the true law cannot be written as `ET` over `T`.  The telescoping of `trueExp_le` still works on the TRUE masses `M_d(h) = P(W, hist d = h)`:

* `joint_eq` : `P(W, hist d = h, hist (d+1) = h') = M_d(h) T d h h'` (zero-mass `h` included).
* `tower` : `M_{d+1}(h') = ∑_h P(W, hist d = h, hist (d+1) = h')`.
* `proc_step` : `∑_{h'} M_{d+1}(h') V_{d+1}(h') ≤ ∑_h M_d(h) V_d(h)` for the model value `V_d(h) = vrec (4-d) d (stat h) (pre h)`, by `oneStep`.
* `proc_le` : `∑_h M_4(h) g (pre h) (stat h) ≤ P(W) vrec 4 0 (stat h0) (pre h0)` for nonnegative monotone `g`; the history starts at `h0` on `W`.
* `proc_dom` : the (unnormalised) true law of (resolution vector, end status) is dominated by `P(W)` times the model law.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
noncomputable section

namespace CondData
variable {A H : Type} [Fintype A] [Fintype H] [DecidableEq H] (D : CondData A H)

theorem M_nonneg (n : ℕ) (h : H) : 0 ≤ D.M n h := probNN _

theorem joint_eq (d : Fin 4) (h h' : H) :
    probability (fun y => D.W y ∧ D.hist d.val y = h ∧ D.hist (d.val + 1) y = h') =
      D.M d.val h * D.T d h h' := by
  by_cases hM : D.M d.val h = 0
  · have hle : probability (fun y => D.W y ∧ D.hist d.val y = h ∧ D.hist (d.val + 1) y = h') ≤
        D.M d.val h := probMono fun y hy => ⟨hy.1, hy.2.1⟩
    have h0 : 0 ≤ probability (fun y => D.W y ∧ D.hist d.val y = h ∧ D.hist (d.val + 1) y = h') :=
      probNN _
    rw [hM] at hle ⊢
    rw [zero_mul]
    exact le_antisymm hle h0
  · unfold T
    rw [if_neg hM]
    field_simp

theorem tower (n : ℕ) (h' : H) :
    D.M (n + 1) h' = ∑ h : H, probability (fun y => D.W y ∧ D.hist n y = h ∧ D.hist (n + 1) y = h') := by
  have hp := prob_partition (fun y => D.W y ∧ D.hist (n + 1) y = h') (fun y => D.hist n y)
    (fun _ => True)
  calc D.M (n + 1) h'
      = probability (fun y => (D.W y ∧ D.hist (n + 1) y = h') ∧ True) :=
        prob_congr fun y => by tauto
    _ = ∑ h : H, (if True then probability (fun y => (D.W y ∧ D.hist (n + 1) y = h') ∧ D.hist n y = h)
          else 0) := hp.symm
    _ = _ := Finset.sum_congr rfl fun h _ => by
        rw [if_pos trivial]
        exact prob_congr fun y => by tauto

theorem proc_step {R : Rows} (hR : R.Good) {pat : Pat} (hb : TrueStepBounds D.step R pat)
    (g : Res → St → ℚ) (g0 : ∀ p s, 0 ≤ g p s) (gm : ∀ s p p', p ≤ p' → g p s ≤ g p' s)
    (n : ℕ) (hn : n < 4) :
    ∑ h', D.M (n + 1) h' * vrec R pat g (4 - (n + 1)) (n + 1) (D.stat h') (D.pre h') ≤
      ∑ h, D.M n h * vrec R pat g (4 - n) n (D.stat h) (D.pre h) := by
  have e1 : 4 - n = (3 - n) + 1 := by omega
  have e2 : 4 - (n + 1) = 3 - n := by omega
  rw [e1, e2]
  calc ∑ h', D.M (n + 1) h' * vrec R pat g (3 - n) (n + 1) (D.stat h') (D.pre h')
      = ∑ h', (∑ h, D.M n h * D.T ⟨n, hn⟩ h h') * vrec R pat g (3 - n) (n + 1) (D.stat h') (D.pre h') := by
        refine Finset.sum_congr rfl fun h' _ => ?_
        rw [D.tower n h']
        congr 1
        exact Finset.sum_congr rfl fun h _ => D.joint_eq ⟨n, hn⟩ h h'
    _ = ∑ h, D.M n h * ∑ h', D.T ⟨n, hn⟩ h h' * vrec R pat g (3 - n) (n + 1) (D.stat h') (D.pre h') := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => by ring
    _ ≤ ∑ h, D.M n h * vrec R pat g (3 - n + 1) n (D.stat h) (D.pre h) :=
        Finset.sum_le_sum fun h _ =>
          mul_le_mul_of_nonneg_left (oneStep D.step hR hb g g0 gm ⟨n, hn⟩ (3 - n) h) (D.M_nonneg n h)

theorem proc_le {R : Rows} (hR : R.Good) {pat : Pat} (hb : TrueStepBounds D.step R pat)
    (g : Res → St → ℚ) (g0 : ∀ p s, 0 ≤ g p s) (gm : ∀ s p p', p ≤ p' → g p s ≤ g p' s)
    (h0 : H) (h0W : ∀ y, D.W y → D.hist 0 y = h0) :
    ∑ h, D.M 4 h * g (D.pre h) (D.stat h) ≤
      probability D.W * vrec R pat g 4 0 (D.stat h0) (D.pre h0) := by
  have hS : ∀ n, n ≤ 4 → ∑ h, D.M n h * vrec R pat g (4 - n) n (D.stat h) (D.pre h) ≤
      ∑ h, D.M 0 h * vrec R pat g 4 0 (D.stat h) (D.pre h) := by
    intro n
    induction n with
    | zero => intro _; exact le_rfl
    | succ n ih =>
      intro hn
      exact (D.proc_step hR hb g g0 gm n (by omega)).trans (ih (by omega))
  have h4 := hS 4 le_rfl
  have hv : ∀ h : H, vrec R pat g (4 - 4) 4 (D.stat h) (D.pre h) = g (D.pre h) (D.stat h) :=
    fun h => rfl
  simp only [hv] at h4
  have hM0 : D.M 0 h0 = probability D.W :=
    prob_congr fun y => ⟨fun hy => hy.1, fun hy => ⟨hy, h0W y hy⟩⟩
  have e0 : ∑ h, D.M 0 h * vrec R pat g 4 0 (D.stat h) (D.pre h) =
      probability D.W * vrec R pat g 4 0 (D.stat h0) (D.pre h0) := by
    rw [Finset.sum_eq_single h0]
    · rw [hM0]
    · intro h _ hne
      have : D.M 0 h = 0 := prob_zero _ fun y hy => hne (hy.2.symm.trans (h0W y hy.1))
      rw [this, zero_mul]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  rw [e0] at h4
  exact h4

/-- **True dominance.**  The unnormalised true law of (resolution vector, end status) of the process is dominated by `P(W)` times the model law. -/
theorem proc_dom {R : Rows} (hR : R.Good) {pat : Pat} (hb : TrueStepBounds D.step R pat)
    (h0 : H) (h0W : ∀ y, D.W y → D.hist 0 y = h0) :
    Dominates (fun x : RE => ∑ h, D.M 4 h * ptInd x (D.pre h) (D.stat h))
      (fun x : RE => probability D.W * modelJ R pat (D.stat h0) (D.pre h0) x) := by
  intro U hU
  have hg0 : ∀ p s, 0 ≤ upInd U p s := fun p s => upInd_nonneg U p s
  have key := D.proc_le hR hb (upInd U) hg0 (upInd_mono hU) h0 h0W
  have e1 : ∑ x ∈ U, ∑ h, D.M 4 h * ptInd x (D.pre h) (D.stat h) =
      ∑ h, D.M 4 h * upInd U (D.pre h) (D.stat h) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.mul_sum, sum_ptInd]
  have e2 : ∑ x ∈ U, probability D.W * modelJ R pat (D.stat h0) (D.pre h0) x =
      probability D.W * vrec R pat (upInd U) 4 0 (D.stat h0) (D.pre h0) := by
    rw [← Finset.mul_sum]
    congr 1
    unfold modelJ
    rw [← vrec_sum R pat U (fun x p s => ptInd x p s)]
    simp_rw [sum_ptInd]
  rw [e1, e2]
  exact key

end CondData

#print axioms CondData.proc_le
#print axioms CondData.proc_dom
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
