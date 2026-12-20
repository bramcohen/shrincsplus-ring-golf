import Uniform2754IncompletePathPaid
import Uniform2754IncompleteWaveAllCuts
import Uniform2754IncompleteForestBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

abbrev PrefixBox (q : ℕ) := OrbitLimits.Suffix.AnyCut.Box q

def PrefixCover (A : Row t) (k : Fin 3) (v : Term t) (C : ℚ)
    (E : Bucket q × Ticket → Prop) : Prop :=
  ∃ (m : ℕ) (X : Fin m → PrefixBox q),
    (∀ z, E z → 1 ≤ ∑ i, ((X i).weight : ℚ) * Masks.ind ((X i).hits k t z)) ∧
    match v.route with
    | .cut B => (∀ i, Visible k t B (X i)) ∧
        ∀ r ≤ q, r ≠ 1 → ∑ i, (X i).mass k t * marksAt A.roots (X i).D r ≤ C * (v.marks r : ℚ)
    | .path => (∑ i, (X i).mass k t) ≤ C * (v.marks 0 : ℚ) ∧
        ∀ i, PathBill.Ready (X i) k t

structure SuffixChecks (A : Row t) (q : ℕ) : Prop where
  cuts : EarlyCut.CutChecks A
  path : PathBill.Checks q

variable {A : Row t} {C : ℚ} {v : Term t} {E : Bucket q × Ticket → Prop}

theorem PrefixCover.covered (h : PrefixCover A k v C E) (checks : SuffixChecks A q)
    (lo : 4 ≤ q) (hi : q ≤ 28) (start : 1 ≤ t) (stop : t ≤ 28) : Covered A k v C E := by
  obtain ⟨m,X,cov,law⟩ := h
  refine ⟨m,X,cov,?_⟩
  cases eq : v.route with
  | cut B =>
    rw [eq] at law
    exact ⟨EarlyCut.CutChecks.pays A checks.cuts stop k q B,law⟩
  | path =>
    rw [eq] at law
    exact ⟨law.1,fun i => checks.path.box lo hi start (by omega) A (law.2 i)⟩

#print axioms PrefixCover.covered
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
