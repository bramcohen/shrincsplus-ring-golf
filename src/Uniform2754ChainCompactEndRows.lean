import Uniform2754ChainCompactMixRoute
namespace Uniform2754.ChainCompact.End
open Finset Mix Cell
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option exponentiation.threshold 100000

/-- Dense triangular order. The a-th row has n+1-a columns. -/
def first (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | a+1 => first n a + (n+1-a)
def pos (n a b : ℕ) := first n a + b

theorem first_mono (n : ℕ) : Monotone (first n) :=
  monotone_nat_of_le_succ (fun i => by rw [first]; omega)

theorem before (n a b c d : ℕ) (h : a+b ≤ n) (lt : a < c) : pos n a b < pos n c d := by
  have e := first_mono n (show a+1 ≤ c from lt)
  rw [first] at e
  unfold pos
  omega

theorem position_eq (n a b c d : ℕ) (h : a+b ≤ n) (j : c+d ≤ n)
    (e : pos n a b = pos n c d) : a=c ∧ b=d := by
  have eq : a=c := by
    rcases lt_trichotomy a c with p|p|p
    · exact False.elim ((before _ _ _ _ _ h p).ne e)
    · exact p
    · exact False.elim ((before _ _ _ _ _ j p).ne e.symm)
  subst c
  exact ⟨rfl, Nat.add_left_cancel e⟩

def rawAt (n blob a b : ℕ) := fieldAt 2080 blob (pos n a b)
def row (n blob a b i : ℕ) := fieldAt 160 (rawAt n blob a b) i
def cells (n blob : ℕ) : List Outcome :=
  ((List.range (n+1)).flatMap fun a =>
    (List.range (n+1-a)).map fun b => (⟨a,b,rawAt n blob a b⟩ : Outcome)).filter
      (fun o => o.raw != 0)

theorem member (n blob : ℕ) (o : Outcome) :
    o ∈ cells n blob ↔ o.a + o.b ≤ n ∧ o.raw = rawAt n blob o.a o.b ∧ o.raw ≠ 0 := by
  cases o with
  | mk a b x =>
    simp only [cells,List.mem_filter,List.mem_flatMap,List.mem_range,List.mem_map,
      Outcome.mk.injEq,bne_iff_ne]
    constructor
    · rintro ⟨⟨c,hc,d,hd,rfl,rfl,rfl⟩,nz⟩
      exact ⟨by omega,rfl,nz⟩
    · rintro ⟨h,rfl,nz⟩
      exact ⟨⟨a,by omega,b,by omega,rfl,rfl,rfl⟩,nz⟩

theorem cell_columns (n blob : ℕ) (o : Outcome) (h : o ∈ cells n blob) (i : ℕ) :
    fieldAt 160 o.raw i = row n blob o.a o.b i := by
  unfold row
  rw [(member n blob o).mp h |>.2.1]

theorem cell_mass (n blob : ℕ) (o : Outcome) (h : o ∈ cells n blob) :
    rawMass o = row n blob o.a o.b 0 + ∑ i : Fin 12, row n blob o.a o.b (i+1) := by
  simp only [rawMass,mass_eq,fixed,coeff,one_mul,cell_columns n blob o h]

/-- The collapsed mass includes the factor 2048 shared by the flat and all bins. -/
def survivor (k m : ℕ) (os : List Outcome) (i : ℕ) :=
  (os.map fun o => if o.a+o.b+i = k+m then rawMass o else 0).sum

def histCheck (k m blob : ℕ) (hist : ℕ → ℕ) :=
  (List.range (k+m+1)).all fun i =>
    decide (survivor k m (cells (k+m) blob) i = 2048*hist i)

theorem recover_hist (k m blob : ℕ) (hist : ℕ → ℕ) (h : histCheck k m blob hist = true)
    (i : ℕ) (hi : i ≤ k+m) :
    survivor k m (cells (k+m) blob) i = 2048*hist i :=
  of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr (by omega)))

#print axioms position_eq
#print axioms cell_mass
#print axioms recover_hist
end Uniform2754.ChainCompact.End
