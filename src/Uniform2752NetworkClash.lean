import Uniform2752Clash
import Uniform2752JoinTails
import Uniform2752Trees

/-! The limb-clash event of the 2,752 trees. Every join of a tree reads its two children through
residues of 64-bit-plus-`l`-bit limbs of a random function on the addresses it asks for. The event
`clash` says that two different addresses of one join get the same limb. Each join costs `2^-96`
(`Uniform2752.Clash.groupClash`, at most 32768 addresses); a union bound over the at most `1023`
joins of a tree (at most `991` joins in all, `255` charged ones) gives `2^-86`.
This is the proof of the hypothesis `Cover.other_le : pr other ≤ 1 / 2^86` of
`Uniform2752.JoinTails.Cover`. -/

namespace Uniform2752.NetworkClash
open ShrincsGolfCandidate.Match Uniform2752.Clash Uniform2752.JoinTails Finset
set_option autoImplicit false

/-- One join: the sample space splits as a prefix and a random function on the addresses of the
join, and the prefix fixes which address (`seen`) each of the at most 10,988 inputs reads. -/
structure JoinClash (Ω : Type) (l : ℕ) where
  γ : Type
  P : Type
  I : Type
  [fγ : Fintype γ]
  [dγ : DecidableEq γ]
  [fP : Fintype P]
  [nP : Nonempty P]
  [fI : Fintype I]
  split : Ω ≃ P × (γ → Limb l)
  seen : P → I → γ
  small : Fintype.card I ≤ 10988

namespace JoinClash
variable {Ω : Type} [Fintype Ω] {l : ℕ}

/-- Two different addresses of the join have the same limb. -/
def clash (j : JoinClash Ω l) (o : Ω) : Prop :=
  ∃ x y : j.I, j.seen (j.split o).1 x ≠ j.seen (j.split o).1 y ∧
    limb (2^64) l ((j.split o).2 (j.seen (j.split o).1 y)) =
      limb (2^64) l ((j.split o).2 (j.seen (j.split o).1 x))

theorem collision (j : JoinClash Ω l) (hl : l = 119 ∨ l = 120) : pr j.clash ≤ 1 / 2^96 := by
  letI := j.fγ
  letI := j.dγ
  letI := j.fP
  haveI := j.nP
  letI := j.fI
  rw [← pr_equiv j.split.symm j.clash]
  apply pr_prod_le
  intro p
  simp only [clash, Equiv.apply_symm_apply]
  exact groupClash hl (j.seen p) (j.small.trans (by norm_num))

end JoinClash

section Network
variable {Ω : Type} [Fintype Ω]

/-- The limb-clash event of a family of joins: some join has a clash. -/
def clash {J : Type} {l : J → ℕ} (joins : (a : J) → JoinClash Ω (l a)) (o : Ω) : Prop :=
  ∃ a, (joins a).clash o

/-- Union bound: at most `1023` joins, each at `2^-96`, is at most `2^-86`. -/
theorem network_collision {J : Type} [Fintype J] (hJ : Fintype.card J ≤ 1023) {l : J → ℕ}
    (hl : ∀ a, l a = 119 ∨ l a = 120) (joins : (a : J) → JoinClash Ω (l a)) :
    pr (clash joins) ≤ 1 / 2^86 := by
  have h := pr_exists univ (fun a => (joins a).clash) (1 / 2^96) fun a _ => (joins a).collision (hl a)
  simp only [mem_univ, true_and, card_univ] at h
  refine h.trans ?_
  have c : (Fintype.card J : ℝ) ≤ 1023 := by exact_mod_cast hJ
  calc (Fintype.card J : ℝ) * (1 / 2^96) ≤ 1023 * (1 / 2^96) := by gcongr
    _ ≤ 1 / 2^86 := by norm_num

/-- The priced positions: at most `255` of them. -/
theorem sites_collision (sites : Finset Site) {l : sites → ℕ} (hl : ∀ a, l a = 119 ∨ l a = 120)
    (joins : (a : sites) → JoinClash Ω (l a)) : pr (clash joins) ≤ 1 / 2^86 := by
  refine network_collision ?_ hl joins
  rw [Fintype.card_coe]
  exact (card_le_univ sites).trans (site_count.le.trans (by norm_num))

/-- All the joins of a lower tree, charged or not (`Trees.groupCount`: 511, 991, 511). -/
theorem tree_collision (i : Fin 3) {l : Fin (Trees.ht i).groups → ℕ}
    (hl : ∀ a, l a = 119 ∨ l a = 120) (joins : (a : Fin (Trees.ht i).groups) → JoinClash Ω (l a)) :
    pr (clash joins) ≤ 1 / 2^86 := by
  refine network_collision ?_ hl joins
  rw [Fintype.card_fin, (Trees.counts i).2]
  fin_cases i <;> decide

#print axioms network_collision
#print axioms sites_collision
#print axioms tree_collision
end Network

/-- Feed `Cover.other` with the clash event of the joins. The covering premise is the one of
`Cover`, with `other` replaced by the clash. -/
def Cover.ofClash {Ω : Type} [Fintype Ω] {i : Fin 3} {fail : Ω → Prop}
    (sites : Finset Site) (draws : (j : sites) → Draw i j.val.1 Ω)
    (remainder : Ω → Prop) (remainder_le : pr remainder ≤ 1 / 2^87)
    {l : sites → ℕ} (hl : ∀ a, l a = 119 ∨ l a = 120) (joins : (a : sites) → JoinClash Ω (l a))
    (covers : ∀ ω, fail ω → ((∃ j, (draws j).short ω) ∨ remainder ω) ∨ clash joins ω) :
    JoinTails.Cover i fail where
  sites := sites
  draws := draws
  remainder := remainder
  remainder_le := remainder_le
  other := clash joins
  other_le := sites_collision sites hl joins
  covers := covers

#print axioms JoinClash.collision
#print axioms network_collision
#print axioms sites_collision
#print axioms tree_collision
end Uniform2752.NetworkClash
