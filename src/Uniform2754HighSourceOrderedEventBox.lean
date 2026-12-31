import Uniform2754HighSourceOrderedEventFinal
import Uniform2754HighSourceInitial
/-!
`bucket_factor` in the box form (amine-s1).  DRAFT, UNTESTED (not built).  All proofs are explicit.  Additive.

* `lawB H out zc` : the unnormalised helper laws of a box `H`: `none` the point mass at `zc` (the degenerate cover), `some i` the law `z ↦ P(H i, out = z)` (mass `P(H i)`).
* `box_factor` : for every `G` on joint outcomes,
  `avg_b [ind (history H b) * G (outcomes of b)] = ∑_f (∏_o lawB o (f o)) * G f`  (independence of the coordinates of the uniform product law, `independent`; `Masks.allProduct`).
* `bucketLawP_of_box` : the box factor `∏_i P(H i)` carried outside, `BucketLawP` for `trueLaw (some i) z = P(H i, out = z) / P(H i)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- The unnormalised laws of a box: the point mass at `zc` for the cover, `P(H i, out = z)` for helper `i`. -/
def lawB {q : ℕ} (H : Fin q → Ticket → Prop) (out : Ticket → RE) (zc : RE) :
    Option (Fin q) → RE → ℚ
  | none => fun z => if z = zc then 1 else 0
  | some i => fun z => probability (fun y => H i y ∧ out y = z)

theorem box_factor {q : ℕ} (H : Fin q → Ticket → Prop) (out : Ticket → RE) (zc : RE)
    (G : (Option (Fin q) → RE) → ℚ) :
    avg (fun b : Bucket q => Masks.ind (history H b) *
        G (fun o => Option.elim o zc (fun i => out (b i)))) =
      ∑ f : Option (Fin q) → RE, (∏ o, lawB H out zc o (f o)) * G f := by
  classical
  have e1 : ∀ b : Bucket q, G (fun o => Option.elim o zc (fun i => out (b i))) =
      ∑ f : Option (Fin q) → RE,
        (if f = (fun o => Option.elim o zc (fun i => out (b i))) then (1 : ℚ) else 0) * G f := by
    intro b
    simp [ite_mul]
  have hlin : ∀ (c d : ℚ) (P : Bucket q → ℚ), avg (fun b => c * P b * d) = c * avg P * d := by
    intro c d P
    unfold avg
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have e2 : ∀ f : Option (Fin q) → RE,
      avg (fun b : Bucket q => Masks.ind (history H b) *
        ((if f = (fun o => Option.elim o zc (fun i => out (b i))) then (1 : ℚ) else 0) * G f)) =
      (∏ o, lawB H out zc o (f o)) * G f := by
    intro f
    obtain ⟨g, hg⟩ : ∃ g : Fin q → Ticket → ℚ,
        g = fun i y => Masks.ind (H i y) * (if out y = f (some i) then 1 else 0) := ⟨_, rfl⟩
    have hfun : ∀ b : Bucket q, Masks.ind (history H b) *
        ((if f = (fun o => Option.elim o zc (fun i => out (b i))) then (1 : ℚ) else 0) * G f) =
        (if f none = zc then (1 : ℚ) else 0) * (∏ i, g i (b i)) * G f := by
      intro b
      have h1 : Masks.ind (history H b) = ∏ i, Masks.ind (H i (b i)) :=
        Masks.allProduct (fun i => H i (b i))
      have hiff : f = (fun o => Option.elim o zc (fun i => out (b i))) ↔
          (f none = zc ∧ ∀ i, out (b i) = f (some i)) := by
        constructor
        · rintro rfl; exact ⟨rfl, fun i => rfl⟩
        · rintro ⟨hn, hall⟩
          funext o
          cases o with
          | none => exact hn
          | some i => exact (hall i).symm
      have hprod : (∏ i, (if out (b i) = f (some i) then (1 : ℚ) else 0)) =
          if ∀ i, out (b i) = f (some i) then 1 else 0 := by
        have := Masks.allProduct (fun i => out (b i) = f (some i))
        unfold Masks.ind at this
        convert this.symm
      have hgp : (∏ i, g i (b i)) =
          (∏ i, Masks.ind (H i (b i))) * ∏ i, (if out (b i) = f (some i) then (1 : ℚ) else 0) := by
        rw [← Finset.prod_mul_distrib, hg]
      rw [h1, hgp, hprod]
      by_cases hn : f none = zc
      · by_cases hall : ∀ i, out (b i) = f (some i)
        · rw [if_pos (hiff.mpr ⟨hn, hall⟩), if_pos hn, if_pos hall]
          ring
        · rw [if_neg (fun h => hall (hiff.mp h).2), if_pos hn, if_neg hall]
          ring
      · rw [if_neg (fun h => hn (hiff.mp h).1), if_neg hn]
        simp
    have hag : ∀ i, avg (g i) = probability (fun y => H i y ∧ out y = f (some i)) := by
      intro i
      rw [hg]
      unfold probability
      congr 1
      funext y
      by_cases h1 : H i y <;> by_cases h2 : out y = f (some i) <;> simp [Masks.ind, h1, h2]
    have hpo : (∏ o, lawB H out zc o (f o)) =
        (if f none = zc then (1 : ℚ) else 0) *
          ∏ i, probability (fun y => H i y ∧ out y = f (some i)) := by
      rw [Fintype.prod_option]
      rfl
    rw [show (fun b : Bucket q => Masks.ind (history H b) *
        ((if f = (fun o => Option.elim o zc (fun i => out (b i))) then (1 : ℚ) else 0) * G f)) =
        fun b => (if f none = zc then (1 : ℚ) else 0) * (∏ i, g i (b i)) * G f from funext hfun,
      hlin, independent g, hpo]
    simp only [hag]
  calc avg (fun b : Bucket q => Masks.ind (history H b) *
        G (fun o => Option.elim o zc (fun i => out (b i))))
      = avg (fun b : Bucket q => ∑ f : Option (Fin q) → RE, Masks.ind (history H b) *
          ((if f = (fun o => Option.elim o zc (fun i => out (b i))) then (1 : ℚ) else 0) * G f)) := by
        congr 1
        funext b
        rw [e1 b, Finset.mul_sum]
    _ = ∑ f : Option (Fin q) → RE, avg (fun b : Bucket q => Masks.ind (history H b) *
          ((if f = (fun o => Option.elim o zc (fun i => out (b i))) then (1 : ℚ) else 0) * G f)) := by
        unfold avg
        rw [Finset.sum_comm, Finset.sum_div]
    _ = _ := Finset.sum_congr rfl fun f _ => e2 f

/-- **`bucket_factor`, box form, as `BucketLawP`.**  `Pb` is the bucket probability with the box factor `∏_i P(H i)` carried outside. -/
theorem bucketLawP_of_box {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4))
    (F : (Fin q → St) → ℚ) (C : Res → ℚ) (H : Fin q → Ticket → Prop) (out : Ticket → RE) (zc : RE)
    (hcover : CoverBounds C (fun z => if z = zc then 1 else 0))
    (hPos : ∀ i, 0 < probability (H i)) (Pb : ℚ)
    (hPb : Pb * ∏ i, probability (H i) =
      avg (fun b : Bucket q => Masks.ind (history H b) *
        GfunP Rd pd F (fun o => Option.elim o zc (fun i => out (b i))))) :
    BucketLawP Rd pd F C Pb
      (fun o => Option.elim o (fun z => if z = zc then (1 : ℚ) else 0)
        (fun i z => probability (fun y => H i y ∧ out y = z) / probability (H i))) := by
  have hne : (∏ i, probability (H i)) ≠ 0 :=
    (Finset.prod_pos fun i _ => hPos i).ne'
  refine ⟨?_, hcover, ?_⟩
  · have hbf := box_factor H out zc (GfunP Rd pd F)
    rw [← hPb] at hbf
    have hsplit : ∀ f : Option (Fin q) → RE,
        (∏ o, lawB H out zc o (f o)) =
          (∏ i, probability (H i)) * ∏ o, Option.elim o (fun z => if z = zc then (1 : ℚ) else 0)
            (fun i z => probability (fun y => H i y ∧ out y = z) / probability (H i)) (f o) := by
      intro f
      rw [Fintype.prod_option, Fintype.prod_option]
      have : (∏ i, probability (fun y => H i y ∧ out y = f (some i))) =
          (∏ i, probability (H i)) * ∏ i, probability (fun y => H i y ∧ out y = f (some i)) /
            probability (H i) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have := (hPos i).ne'
        field_simp
      simp only [Option.elim, lawB]
      rw [this]
      ring
    have hsum : ∑ f : Option (Fin q) → RE, (∏ o, lawB H out zc o (f o)) * GfunP Rd pd F f =
        (∏ i, probability (H i)) * ∑ f : Option (Fin q) → RE,
          (∏ o, Option.elim o (fun z => if z = zc then (1 : ℚ) else 0)
            (fun i z => probability (fun y => H i y ∧ out y = z) / probability (H i)) (f o)) *
            GfunP Rd pd F f := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by rw [hsplit f, mul_assoc]
    rw [hsum] at hbf
    exact mul_right_cancel₀ hne (hbf.trans (mul_comm _ _))
  · intro o z
    cases o with
    | none => exact ite_nonneg zero_le_one le_rfl
    | some i => exact div_nonneg (probNN _) (hPos i).le

#print axioms box_factor
#print axioms bucketLawP_of_box
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
