import Uniform2754IncompletePrefixCover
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

variable {ι : Type} [Fintype ι] {A : Row t} {v : Term t} {C : ℚ}
variable {E : Bucket q × Ticket → Prop}

theorem constantMark (R : Roots) (D : Fin q → Option OrbitLimits.Spot) :
    marksAt R D 0 = 1 := by
  have eq : univ.filter (fun s : Finset (Fin q) => s.card = 0) = {∅} := by
    ext s
    simp
  rw [marksAt,eq,sum_singleton,markWeight,prod_empty]

def Required (v : Term t) (r : ℕ) :=
  match v.route with
  | .cut _ => r ≠ 1
  | .path => r = 0

def Admits (v : Term t) (k : Fin 3) (X : PrefixBox q) :=
  match v.route with
  | .cut B => Visible k t B X
  | .path => PathBill.Ready X k t

theorem familyCover (X : ι → PrefixBox q)
    (cov : ∀ z, E z → 1 ≤ ∑ i, ((X i).weight : ℚ) * Masks.ind ((X i).hits k t z))
    (ok : ∀ i, Admits v k (X i))
    (fee : ∀ r ≤ q, Required v r →
      ∑ i, (X i).mass k t * marksAt A.roots (X i).D r ≤ C * (v.marks r : ℚ)) :
    PrefixCover A k v C E := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,fun i => X (e i),?_,?_⟩
  · intro z h
    exact (cov z h).trans_eq (e.sum_comp
      (fun i => ((X i).weight : ℚ) * Masks.ind ((X i).hits k t z))).symm
  cases eq : v.route with
  | cut B =>
    refine ⟨fun i => by simpa [Admits,eq] using ok (e i),?_⟩
    intro r le ne
    exact (e.sum_comp (fun i => (X i).mass k t * marksAt A.roots (X i).D r)).le.trans
      (fee r le (by simpa [Required,eq] using ne))
  | path =>
    refine ⟨?_,fun i => by simpa [Admits,eq] using ok (e i)⟩
    refine (e.sum_comp (fun i => (X i).mass k t)).le.trans ?_
    simpa only [constantMark,mul_one] using fee 0 (Nat.zero_le _) (by simp [Required,eq])

#print axioms familyCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
