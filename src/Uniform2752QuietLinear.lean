import Uniform2752QuietIterate

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): third step of `QuietSurvivorLink` (docs/reduction/Uniform2754WorkerThreeQuiet.md §1,
the expansion `D_t = U^t D_a + ∑ U^(t-1-r) I_r` uses that the propagation is additive and monotone).
Statement first. `Le p q` is the pointwise order at residues `< 2049`; `vadd`, `vsmul` are pointwise sum and scalar
multiple. `Ui_le`: `Ui cs` is monotone for `Le`. `Ui_add`, `Ui_smul`: `Ui cs` is additive and homogeneous.
`Ui_between`: if `v` lies between `k` and `K` times the residue counts of `[b, b + L)` (for `Le`), then after a list `cs`
of bits (each `≤ 1`), for `1 ≤ b` and `r < 2049`,
`k * (2 ^ cs.length * L / 2049) ≤ Ui cs v r ≤ K * ceiling (2 ^ cs.length * L)`.
The hypotheses are jointly satisfiable (`v = vsmul k (cnt b L)` with `k = K`, any bits, `b ≥ 1`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- Pointwise order at the residues `r < 2049`. -/
def Le (p q : ℕ → ℕ) : Prop := ∀ r, r < 2049 → p r ≤ q r

/-- Pointwise sum. -/
def vadd (p q : ℕ → ℕ) : ℕ → ℕ := fun r => p r + q r

/-- Pointwise scalar multiple. -/
def vsmul (k : ℕ) (p : ℕ → ℕ) : ℕ → ℕ := fun r => k * p r

theorem U_le (c : ℕ) {p q : ℕ → ℕ} (h : Le p q) : Le (U c p) (U c q) := by
  intro r _
  simp only [U]
  exact Nat.add_le_add (h _ (Nat.mod_lt _ (by decide))) (h _ (Nat.mod_lt _ (by decide)))

theorem Ui_le (cs : List ℕ) : ∀ {p q : ℕ → ℕ}, Le p q → Le (Ui cs p) (Ui cs q) := by
  induction cs with
  | nil => intro p q h; exact h
  | cons c cs ih => intro p q h; exact ih (U_le c h)

theorem U_add (c : ℕ) (p q : ℕ → ℕ) : U c (vadd p q) = vadd (U c p) (U c q) := by
  funext r
  simp only [U, vadd]
  omega

theorem U_smul (c k : ℕ) (p : ℕ → ℕ) : U c (vsmul k p) = vsmul k (U c p) := by
  funext r
  simp only [U, vsmul]
  exact (Nat.mul_add k _ _).symm

theorem Ui_add (cs : List ℕ) : ∀ (p q : ℕ → ℕ), Ui cs (vadd p q) = vadd (Ui cs p) (Ui cs q) := by
  induction cs with
  | nil => intro p q; rfl
  | cons c cs ih => intro p q; simp only [Ui]; rw [U_add]; exact ih _ _

theorem Ui_smul (cs : List ℕ) (k : ℕ) : ∀ (p : ℕ → ℕ), Ui cs (vsmul k p) = vsmul k (Ui cs p) := by
  induction cs with
  | nil => intro p; rfl
  | cons c cs ih => intro p; simp only [Ui]; rw [U_smul]; exact ih _

theorem Ui_between (cs : List ℕ) (hcs : ∀ c ∈ cs, c ≤ 1) (b L k K : ℕ) (v : ℕ → ℕ)
    (hlo : Le (vsmul k (cnt b L)) v) (hhi : Le v (vsmul K (cnt b L))) (hb : 1 ≤ b)
    (r : ℕ) (hr : r < 2049) :
    k * ((2 ^ cs.length * L) / 2049) ≤ Ui cs v r ∧
      Ui cs v r ≤ K * ceiling (2 ^ cs.length * L) := by
  have hb' := Ui_cnt_bounds cs hcs b L r hb hr
  have h1 : k * Ui cs (cnt b L) r ≤ Ui cs v r := by
    have := Ui_le cs hlo r hr
    rwa [Ui_smul] at this
  have h2 : Ui cs v r ≤ K * Ui cs (cnt b L) r := by
    have := Ui_le cs hhi r hr
    rwa [Ui_smul] at this
  exact ⟨le_trans (Nat.mul_le_mul_left k hb'.1) h1, le_trans h2 (Nat.mul_le_mul_left K hb'.2)⟩

#print axioms Ui_le
#print axioms Ui_add
#print axioms Ui_smul
#print axioms Ui_between
end Short2755.Primary.RootGame.Alias29.Reentry
