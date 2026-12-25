import Uniform2752TwoPass
import Uniform2752Bits
namespace Uniform2752.Reuse
open Uniform2752.Residues Uniform2752.Clash
open Alias29.Shortage (Ans)
noncomputable section
set_option autoImplicit false
variable {Ω P γ : Type} [Fintype P] [Nonempty P] [Fintype γ] [DecidableEq γ]
variable {l m n t : ℕ}

structure Raw (Ω P γ : Type) (n : ℕ) where
  split : Ω ≃ P × (γ → Ans)
  address : P → (Fin n ⊕ Fin n) → γ
  first : P → List γ
  fits : ∀ p, (first p).length ≤ n+n
  cap : n ≤ 10988

namespace Raw
variable (s : Raw Ω P γ n)

def seen (p : P) (i : Fin ((n+n)+(n+n))) : γ :=
  let j : Fin (n+n) ⊕ Fin (n+n) := finSumFinEquiv.symm i
  Sum.elim (fun k => s.address p (finSumFinEquiv.symm k))
    (fun k => (s.first p).getD k.val (s.address p (finSumFinEquiv.symm k))) j

theorem covers (p : P) (i : Fin n ⊕ Fin n) :
    ∃ k, s.seen p k = s.address p i := by
  refine ⟨finSumFinEquiv (.inl (finSumFinEquiv i)), ?_⟩
  simp [seen]

theorem early (p : P) (x : γ) (h : x ∈ s.first p) :
    ∃ k, s.seen p k = x := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
  let k : Fin (n+n) := ⟨i, lt_of_lt_of_le hi (s.fits p)⟩
  refine ⟨finSumFinEquiv (.inr k), ?_⟩
  simp only [seen,Equiv.symm_apply_apply,Sum.elim_inr]
  exact List.getD_eq_getElem _ _ hi

def node (hl : l ≤ 128) (hm : 0 < m) (t : ℕ) :
    Node Ω l (Failed l m n t hm) where
  m := m
  n := n
  T := t
  hm := hm
  cost := rfl
  P := P × (γ → Pad l)
  γ := γ
  split := s.split.trans (splitTape P γ l hl)
  address p := s.address p.1
  exam := (n+n)+(n+n)
  small := by have := s.cap; omega
  seen p := s.seen p.1
  covers p i := s.covers p.1 i

theorem raw_value (hl : l ≤ 128) (hm : 0 < m) (t : ℕ) (o : Ω) (x : γ) :
    ((s.node hl hm t).evalAt o x).val =
      ((s.split o).2 x).toNat % 2^l + 2^l * (((s.split o).2 x).toNat / 2^128 % 2^64 % 131) :=
  bits_value hl ((s.split o).2 x)

theorem includes (hl : l ≤ 128) (hm : 0 < m) (t : ℕ) (o : Ω) (x : γ)
    (h : x ∈ s.first (s.split o).1) : (s.node hl hm t).seenAt o x :=
  s.early _ x h
#print axioms Uniform2752.Reuse.Raw.covers
#print axioms Uniform2752.Reuse.Raw.early
#print axioms Uniform2752.Reuse.Raw.raw_value
#print axioms Uniform2752.Reuse.Raw.includes
end Raw
end
end Uniform2752.Reuse
