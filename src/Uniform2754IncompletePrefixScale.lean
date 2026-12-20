import Uniform2754IncompletePrefixFamily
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

def scaleBox (a : ℚ≥0) (X : PrefixBox q) : PrefixBox q :=
  { X with weight := a * X.weight }

theorem scaledFamily {J : ι → Type} [∀ i, Fintype (J i)]
    (X : ∀ i, J i → PrefixBox q) (w : ι → ℚ≥0) (F : ι → Bucket q × Ticket → Prop)
    (outer : ∀ z, E z → 1 ≤ ∑ i, (w i : ℚ) * Masks.ind (F i z))
    (inner : ∀ i z, F i z → 1 ≤ ∑ j, ((X i j).weight : ℚ) * Masks.ind ((X i j).hits k t z))
    (ok : ∀ i j, Admits v k (X i j))
    (fee : ∀ r ≤ q, Required v r →
      ∑ i, (w i : ℚ) * ∑ j, (X i j).mass k t * marksAt A.roots (X i j).D r ≤
        C * (v.marks r : ℚ)) : PrefixCover A k v C E := by
  apply familyCover (fun a : Σ i, J i => scaleBox (w a.1) (X a.1 a.2))
  · intro z hz
    rw [Fintype.sum_sigma]
    refine (outer z hz).trans (sum_le_sum fun i _ => ?_)
    have le : Masks.ind (F i z) ≤
        ∑ j, ((X i j).weight : ℚ) * Masks.ind ((X i j).hits k t z) := by
      unfold Masks.ind
      split
      · exact inner i z ‹_›
      exact sum_nonneg fun j _ => mul_nonneg (by positivity) (by split <;> norm_num)
    have h := mul_le_mul_of_nonneg_left le (w i).property
    rw [mul_sum] at h
    exact h.trans_eq (sum_congr rfl fun j _ => (mul_assoc _ _ _).symm)
  · intro a
    have h := ok a.1 a.2
    unfold Admits at h ⊢
    cases e : v.route with
    | cut B =>
      rw [e] at h
      exact ⟨h.vis,h.time,h.hj,h.ex,h.target,h.helpers⟩
    | path =>
      rw [e] at h
      exact ⟨h.bits,h.target,h.helpers⟩
  intro r le req
  rw [Fintype.sum_sigma]
  refine le_trans (sum_le_sum fun i _ => ?_) (fee r le req)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  simp only [Box.mass,Box.helpers,scaleBox,NNRat.coe_mul,mul_assoc,le_refl]

#print axioms scaledFamily
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
