import Uniform2752Fresh
import Uniform2752ListBudget
namespace Uniform2752.Reuse
open Uniform2752.Residues ShrincsGolfCandidate.Match
open Uniform2752.Clash (Limb)
noncomputable section
set_option autoImplicit false
variable {Ω ι : Type} [Fintype Ω]

structure Join (l : ℕ) (bad : Ω → Prop) (price : ℝ) where
  m : ℕ
  n : ℕ
  T : ℕ
  hm : 0 < m
  cost : Failed l m n T hm = price
  P : Type
  γ : Type
  [pf : Fintype P]
  [pn : Nonempty P]
  [gf : Fintype γ]
  [gd : DecidableEq γ]
  split : Ω ≃ P × (γ → Limb l)
  address : P → (Fin n ⊕ Fin n) → γ
  distinct : ∀ p h, bad (split.symm (p,h)) → Function.Injective (address p)
  short : ∀ p h, bad (split.symm (p,h)) →
       cnt (fun i => matchLabel (2^64) l m hm (h (address p (.inl i))))
           (fun i => matchLabel (2^64) l m hm (h (address p (.inr i)))) < T

theorem Join.bound {l : ℕ} {bad : Ω → Prop} {price : ℝ}
    (j : Join l bad price) : pr bad ≤ price := by
  letI := j.pf
  letI := j.pn
  letI := j.gf
  letI := j.gd
  exact (fresh_pair j.hm j.split j.address bad j.distinct j.short).trans_eq j.cost

def Lists.ofJoins (i : Fin 3) (width : Fin 255 → ℕ)
    (width_ok : ∀ a, width a = 119 ∨ width a = 120) (depth : Fin 255 → Fin 8)
    (short : Fin 255 → Ω → Prop)
    (joins : ∀ a, Join (width a) (short a) (localRate (width a) i (depth a)))
    (clash : Ω → Prop) (collision : pr clash ≤ 1/2^86)
    (list : Ω → List ι)
    (full : ∀ o, ¬clash o → (∀ a, ¬short a o) →
      (list o).Nodup ∧ (list o).length = (Uniform2752.JoinTails.widths i).get 0) : Lists i Ω ι :=
  ⟨width, width_ok, depth, short, fun a => (joins a).bound, clash, collision, list, full⟩

#print axioms Join.bound
#print axioms Lists.ofJoins
end
end Uniform2752.Reuse
