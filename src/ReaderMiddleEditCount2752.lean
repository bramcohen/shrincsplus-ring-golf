import Uniform2754TransportBottomDriverProbe

/-! Independent pair count for ReaderInstalledMiddleEdits2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LiveFees
open Finset
open Uniform2754.Menu
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 10000

def allowedWords (E : Finset Label) : Finset Answer :=
  univ.filter fun t => label t ∉ E

private theorem restricted_fibres {A X : Type} [Fintype A] [Fintype X] [DecidableEq X]
    (f : A → X) (E : Finset X) (den : ℚ) :
    ((univ.filter (fun t => f t ∉ E)).card : ℚ) / den =
      ∑ x ∈ univ \ E, ((univ.filter (fun t => f t = x)).card : ℚ) / den := by
  let s := univ.filter (fun t => f t ∉ E)
  have count := card_eq_sum_card_fiberwise (s := s) (t := univ \ E)
    (f := f) (fun t ht => mem_sdiff.mpr ⟨mem_univ (f t), (mem_filter.mp ht).2⟩)
  change (s.card : ℚ) / den = _
  rw [count, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun x hx => ?_
  have eq : s.filter (fun t => f t = x) = univ.filter (fun t => f t = x) := by
    ext t
    simp only [s, mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp fun h => by rw [h]; exact (mem_sdiff.mp hx).2
  rw [eq]

theorem allowedWords_mass (E : Finset Label) :
    ((allowedWords E).card : ℚ) / 2^256 = norm E :=
  restricted_fibres label E (2^256)

theorem edit_bound {W : Type} (wins paid : Finset W) (excluded : W → Finset Label)
    (accepted : W → Finset Answer) (word : W → Answer) (edit undo : W → Answer → W)
    (capacity : ∀ z ∈ paid, ((accepted z).card : ℚ) ≤ 2^256 * m)
    (small : ∀ w ∈ wins, (excluded w).card ≤ 24)
    (valid : ∀ w ∈ wins, ∀ t ∈ allowedWords (excluded w),
      let z := edit w t
      z ∈ paid ∧ word w ∈ accepted z ∧
        word z = t ∧ undo z (word w) = w) :
    (wins.card : ℚ) ≤ Transport.Probe.ceiling * paid.card := by
  let src : Finset (Σ _ : W, Answer) := wins.sigma fun w => allowedWords (excluded w)
  let dst : Finset (Σ _ : W, Answer) := paid.sigma accepted
  let send : (Σ _ : W, Answer) → (Σ _ : W, Answer) := fun p => ⟨edit p.1 p.2, word p.1⟩
  let back : (Σ _ : W, Answer) → (Σ _ : W, Answer) := fun p => ⟨undo p.1 p.2, word p.1⟩
  have inverse (p) (hp : p ∈ src) : back (send p) = p := by
    obtain ⟨w,t⟩ := p
    obtain ⟨hw,ht⟩ := mem_sigma.mp hp
    obtain ⟨_,_,read,recover⟩ := valid w hw t ht
    exact Sigma.ext recover (heq_of_eq read)
  have inj : src.card ≤ dst.card := by
    refine card_le_card_of_injOn send ?_ ?_
    · rintro ⟨w,t⟩ hp
      obtain ⟨hw,ht⟩ := mem_sigma.mp hp
      obtain ⟨hz,test,_,_⟩ := valid w hw t ht
      exact mem_sigma.mpr ⟨hz, test⟩
    · intro p hp q hq same
      exact (inverse p hp).symm.trans ((congrArg back same).trans (inverse q hq))
  have pos : (0 : ℚ) < 2^256 := by decide +kernel
  change _ ≤ m / (1 - 24*m) * _
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr exact_limits.2.1)]
  calc
    _ = ∑ _w ∈ wins, (1 - 24*m) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (src.card : ℚ) / 2^256 := by
      unfold src
      rw [card_sigma, Nat.cast_sum, sum_div]
      refine sum_le_sum fun w hw => ?_
      rw [allowedWords_mass]
      exact norm_le (small w hw)
    _ ≤ (dst.card : ℚ) / 2^256 := div_le_div_of_nonneg_right (Nat.cast_le.mpr inj) pos.le
    _ ≤ ∑ _z ∈ paid, m := by
      unfold dst
      rw [card_sigma, Nat.cast_sum, sum_div]
      refine sum_le_sum fun z hz => (div_le_iff₀ pos).mpr ?_
      rw [mul_comm]
      exact capacity z hz
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

#print axioms allowedWords_mass
#print axioms edit_bound
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LiveFees
