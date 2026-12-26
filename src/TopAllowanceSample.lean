import TopAllowanceBound
import TreePrice2752
import Uniform2752Residues

/-! A sample of fresh 120-bit low fields at each nonroot join.
The tree and its charges use TreeCost.calls. Each occurrence of a
subtree gets its own data, even if two child shapes coincide. -/

namespace Uniform2752.Top.Allowance
open Trees TreeCost RootRead Finset BigOperators ShrincsGolfCandidate.Match
set_option autoImplicit false
noncomputable section

variable {m C T : ℕ} {p q : Shape}

def pair (m C T : ℕ) {A : Type} [Fintype A] (labels : A → Lists m C)
    (x : Sample p) (y : Sample q) : Sample (.join m C T p q) :=
  let _ := x.finite
  let _ := y.finite
  { Ω := A × x.Ω × y.Ω
    finite := inferInstance
    tape := fun a => (labels a.1, x.tape a.2.1, y.tape a.2.2) }

def Peak (x : Sample p) (L : ℕ → ℕ) : Prop :=
  let _ := x.finite
  ∀ t, (𝔼 a : x.Ω, z ^ calls p t (x.tape a)) ≤ (L t:ℝ)/scale

theorem pair_le {x : Sample p} {y : Sample q} {L R : ℕ → ℕ}
    (hx : Peak x L) (hy : Peak y R) (m C T : ℕ)
    {A : Type} [Fintype A] (labels : A → Lists m C) (t : ℕ) :
    let s := pair m C T labels x y
    let _ := s.finite
    (𝔼 a : s.Ω, z ^ calls _ t (s.tape a)) ≤
      𝔼 a, Reuse.G z (fun i => (L i:ℝ)/scale) (fun i => (R i:ℝ)/scale)
        (Pair.used (C+C) t (labels a)) := by
  let _ := x.finite
  let _ := y.finite
  have hz := zero_le_one.trans RootRead.one_le
  change (𝔼 a : A × x.Ω × y.Ω, z ^ calls (.join m C T p q) t
    (labels a.1, x.tape a.2.1, y.tape a.2.2)) ≤ _
  rw [ex_prod]
  refine ex_le_ex fun a => ?_
  rw [ex_prod]
  simp only [calls, Reuse.G, pow_add, ← mul_expect, ← expect_mul, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hx _) (by positivity)) (hy _)
    (expect_nonneg fun _ _ => by positivity) (by positivity)

def split (C m : ℕ) : (Fin (C+C) → Fin m) ≃ Reuse.Tape C (Fin m) :=
  (finSumFinEquiv (m := C) (n := C)).symm.arrowCongr (Equiv.refl _)

def labels (C : ℕ) (hm : 0 < m) (h : Fin (C+C) → Fin (2^120)) :=
  Child.ordered C m (split C m (residue hm ∘ h))

def sample : (p : Shape) → Sample p
  | .leaf _ => Sample.fixed ()
  | .join m C T p q =>
    if hm : 0 < m then pair m C T (labels C hm) (sample p) (sample q)
    else pair m C T id (sample p) (sample q)

/-- Sufficient coverage of the residue buckets for a pair of lists. -/
def safe (m C : ℕ) :=
  ((2^120/m+1) * m)^(C+C) * scale ≤ (scale+1) * (2^120)^(C+C)

theorem join {L R : ℕ → ℕ} {d : Data} (m C T : ℕ)
    (hx : Peak (sample p) L) (hy : Peak (sample q) R)
    (hm : 0 < m) (sz : C+C < 2^12) (pad : safe m C)
    (ok : verify m C (work L R) d = true) (ne : d ≠ []) :
    Peak (sample (.join m C T p q)) (cost (sheet d)) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  rw [sample, dif_pos hm]
  intro t
  let F (r : Reuse.Tape C (Fin m)) := Reuse.G z (fun i => (L i:ℝ)/scale)
    (fun i => (R i:ℝ)/scale) (Reuse.reach r t)
  have hz := zero_le_one.trans RootRead.one_le
  have h := Residues.listBound _ _ (Clash.buckets (2^120) m hm) (C+C)
    (fun r => F (split C m r)) (fun _ => by unfold F Reuse.G; positivity)
  rw [ex_equiv (split C m) F, Fintype.card_fin, Fintype.card_fin] at h
  refine (pair_le hx hy m C T (labels C hm) t).trans ?_
  simp only [labels, Child.same_reads]
  refine h.trans (le_trans ?_ (moment sz ok ne t))
  refine mul_le_mul_of_nonneg_right ?_ (expect_nonneg fun _ _ => by unfold F Reuse.G; positivity)
  unfold Child.margin
  rw [div_pow, div_le_div_iff₀ (by positivity) positive]
  unfold safe at pad
  exact_mod_cast pad

theorem bottom (n t : ℕ) (hn : n ≤ 14) :
    let p := Trees.full (Trees.full (.leaf 5) n) t
    Peak (sample p) (full p) := by
  intro p u
  let _ := (sample p).finite
  have le (n t : ℕ) : fullReads n t ≤ n+n := (card_filter_le _ _).trans (by simp)
  have cap : bound p u < 2^6 := by
    simp only [p, Trees.full, bound, limit, Shape.out, if_true]
    have l := le n u
    have a := le 5 ((fullReads n u+1)/2)
    have b := le 5 (fullReads n u/2)
    omega
  have h : allFull p := by simp [p, Trees.full, allFull]
  have hz := zero_le_one.trans RootRead.one_le
  by_cases non : Nonempty (sample p).Ω
  · simp only [calls_eq h, Fintype.expect_const]
    exact (pow_le_pow_left₀ hz Child.Deep.unit_le _).trans (power_le _ _ _ cap)
  · have : IsEmpty (sample p).Ω := not_nonempty_iff.mp non
    simp
    positivity

#print axioms pair_le
#print axioms join
#print axioms bottom
end
end Uniform2752.Top.Allowance
