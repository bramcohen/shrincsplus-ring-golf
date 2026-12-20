import Uniform2754IncompletePrefixBill
import Uniform2754IncompleteAssembly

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

def Covered (A : Row t) (k : Fin 3) (v : Term t) (C : ℚ)
    (E : Bucket q × Ticket → Prop) : Prop :=
  ∃ (m : ℕ) (X : Fin m → OrbitLimits.Suffix.AnyCut.Box q),
    (∀ z, E z → 1 ≤ ∑ i, ((X i).weight : ℚ) * Masks.ind ((X i).hits k t z)) ∧
    match v.route with
    | .cut B => FixedSets A k q B ∧ (∀ i, Visible k t B (X i)) ∧
        ∀ r ≤ q, r ≠ 1 → ∑ i, (X i).mass k t * marksAt A.roots (X i).D r ≤ C * (v.marks r : ℚ)
    | .path => (∑ i, (X i).mass k t) ≤ C * (v.marks 0 : ℚ) ∧
        ∀ i, ((X i).weight : ℚ) * probability ((X i).hits k t) ≤
          (X i).mass k t * (rate A.windows A.roots A.rho q t 0 .path : ℚ)

theorem Covered.bound {A : Row t} {v : Term t} {C : ℚ} {E : Bucket q × Ticket → Prop}
    (h : Covered A k v C E) (lo : 4 ≤ q) (hi : q ≤ 28) :
    probability E ≤ C * (A.dot q v : ℚ) := by
  obtain ⟨m,X,cov,law⟩ := h
  cases eq : v.route with
  | cut B =>
    rw [eq] at law
    exact billOfBoxes A v eq lo hi law.1 X law.2.1 E C cov law.2.2
  | path =>
    rw [eq] at law
    refine (weightedCover E (fun i => (X i).hits k t) (fun i => (X i).weight) cov).trans ?_
    refine (sum_le_sum fun i _ => law.2 i).trans ?_
    rw [← sum_mul,Row.dot,eq,sum_eq_single (s:=range (q+1)) 0]
    · push_cast
      rw [mul_comm (rate _ _ _ _ _ _ _ : ℚ),← mul_assoc]
      exact mul_le_mul_of_nonneg_right law.1 (by positivity)
    · intro r _ hr
      simp only [rate,if_neg hr,zero_mul]
    · simp

def Menu (A : Row t) (k : Fin 3) (vs : List (Term t)) (C : ℚ)
    (E : Bucket q × Ticket → Prop) : Prop :=
  ∃ F : Fin vs.length → Bucket q × Ticket → Prop,
    (∀ z, E z → ∃ i, F i z) ∧ ∀ i, Covered A k (vs.get i) C (F i)

theorem Menu.bound {A : Row t} {vs : List (Term t)} {C : ℚ} {E : Bucket q × Ticket → Prop}
    (h : Menu A k vs C E) (lo : 4 ≤ q) (hi : q ≤ 28) :
    probability E ≤ C * (((vs.map (A.dot q)).sum : ℚ≥0) : ℚ) := by
  obtain ⟨F,cov,law⟩ := h
  have eq : (List.ofFn vs.get).map (A.dot q) = vs.map (A.dot q) := by rw [List.ofFn_get]
  rw [←eq,List.map_ofFn,List.sum_ofFn]
  push_cast
  rw [mul_sum]
  exact bucketUnion E univ F _ (fun z hz => by simpa using cov z hz)
    (fun i _ => (law i).bound lo hi)

structure RunCover (A : Row (j.val+1)) (k : Fin 3) (q L : ℕ) : Prop where
  explicit : A.explicitForest L = true → ∀ c, 2 ≤ c → c ≤ q →
    Menu A k (A.forest L c) (2 * ((A.primary L c).mass A.moment q c : ℚ))
      (bySize (q:=q) j k L c)
  area : A.explicitForest L = false →
    Covered A k (A.tilt L) (2 * ((premium A.moment q 0 (A.tiltPrice L) * A.area L : ℚ≥0) : ℚ))
      (fun z : Bucket q × Ticket => ∃ w, runAt j k L w z)

theorem RunCover.bills {A : Row (j.val+1)} (h : RunCover (j:=j) A k q L)
    (lo : 4 ≤ q) (hi : q ≤ 28) : Bills (j:=j) A k q L := by
  constructor
  · intro ex c hc le
    rw [forestBill,NNRat.cast_mul,← mul_assoc]
    exact (h.explicit ex c hc le).bound lo hi
  intro ar
  rw [NNRat.cast_mul,← mul_assoc]
  exact (h.area ar).bound lo hi

theorem paidOfCovers {D : GapData}
    (h : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      ∀ s ∈ range (gapLimit (i.val+1) (j.val+1+11)),
        RunCover (j:=j) (D j k i) k (i.val+1) (s+1)) : Paid D := by
  intro j hj k i lo s hs
  exact (h j hj k i lo s hs).bills lo (by omega)

#print axioms paidOfCovers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
