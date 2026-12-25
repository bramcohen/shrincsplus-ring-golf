import Uniform2752Scan
import Uniform2752Wide
import Uniform2752Joins
namespace Uniform2752.Reuse
open ShrincsGolfCandidate.Match Uniform2752.Residues Uniform2752.Clash Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {Ω : Type} [Fintype Ω] {l : ℕ} {price : ℝ}

structure Node (Ω : Type) (l : ℕ) (price : ℝ) where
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
  exam : ℕ
  small : exam ≤ 46340
  seen : P → Fin exam → γ
  covers : ∀ p i, ∃ k, seen p k = address p i

namespace Node
variable (j : Node Ω l price)
def ready (o : Ω) := Function.Injective (j.address (j.split o).1)
def readAt (o : Ω) (i : Fin j.n ⊕ Fin j.n) :=
  (j.split o).2 (j.address (j.split o).1 i)
def clash (o : Ω) :=
  let a := j.seen (j.split o).1
  let h := (j.split o).2
  ∃ x y, a x ≠ a y ∧ limb (2^64) l (h (a y)) = limb (2^64) l (h (a x))
def short (o : Ω) := j.ready o ∧
  cnt (fun i => matchLabel (2^64) l j.m j.hm (j.readAt o (.inl i)))
      (fun i => matchLabel (2^64) l j.m j.hm (j.readAt o (.inr i))) < j.T
def value (o : Ω) := limb (2^64) l ∘ j.readAt o
def selected (o : Ω) :=
  pairScan j.T (residue _ j.m j.hm) (j.value o ∘ Sum.inl) (j.value o ∘ Sum.inr)

theorem unique (o : Ω) (r : j.ready o) (c : ¬j.clash o) :
    Function.Injective (j.value o) := by
  intro a b e
  apply r
  by_contra h
  obtain ⟨x,hx⟩ := j.covers (j.split o).1 a
  obtain ⟨y,hy⟩ := j.covers (j.split o).1 b
  apply c
  exact ⟨x,y,by rw [hx,hy]; exact h,by rw [hx,hy]; exact e.symm⟩

theorem complete (o : Ω) (r : j.ready o) (c : ¬j.clash o) (s : ¬j.short o) :
    (j.selected o).Nodup ∧ (j.selected o).length = j.T := by
  have u := j.unique o r c
  exact pairScan_ok _ _ _ _ (u.comp Sum.inl_injective) (u.comp Sum.inr_injective)
    (le_of_not_gt (fun h => s ⟨r,h⟩))

def asJoin : Join l j.short price where
  m := j.m
  n := j.n
  T := j.T
  hm := j.hm
  cost := j.cost
  P := j.P
  γ := j.γ
  pf := j.pf
  pn := j.pn
  gf := j.gf
  gd := j.gd
  split := j.split
  address := j.address
  distinct p h b := by simpa only [ready,Equiv.apply_symm_apply] using b.1
  short p h b := by simpa only [readAt,Equiv.apply_symm_apply] using b.2

theorem collision (hl : l = 119 ∨ l = 120) : pr j.clash ≤ 1/2^96 := by
  let _ := j.pf
  let _ := j.pn
  let _ := j.gf
  let _ := j.gd
  rw [← pr_equiv j.split.symm j.clash]
  apply pr_prod_le
  intro p
  simp only [clash,Equiv.apply_symm_apply]
  exact groupClashWide hl (j.seen p) (by simpa using j.small)
#print axioms Uniform2752.Reuse.Node.unique
#print axioms Uniform2752.Reuse.Node.complete
#print axioms Uniform2752.Reuse.Node.collision
end Node
end
end Uniform2752.Reuse
