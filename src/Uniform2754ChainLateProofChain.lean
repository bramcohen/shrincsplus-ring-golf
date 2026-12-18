import Uniform2754ChainLateProofDominance
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def tailProduct (w : Fin 11 → Mask → ℚ) (b : ℕ) (d : Pattern) :=
  ∏ i ∈ univ.filter (fun i : Fin 11 => b ≤ i.val), w i (d i)

theorem peel (w : Fin 11 → Mask → ℚ) (b : Fin 11) (d : Pattern) :
    tailProduct w b.val d = w b (d b) * tailProduct w (b.val+1) d := by
  have h : univ.filter (fun i : Fin 11 => b.val ≤ i.val) =
      insert b (univ.filter (fun i : Fin 11 => b.val+1 ≤ i.val)) := by
    ext i
    simp only [mem_filter,mem_insert,mem_univ,true_and,Fin.ext_iff]
    omega
  rw [tailProduct,h,prod_insert (by simp),tailProduct]

def continues (A : Fin 11 → Bool → Finset Mask) (b : ℕ) (u : Bool) (d : Pattern) :=
  (∀ i : Fin 11, i.val=b → d i ∈ A i u) ∧
  ∀ i l : Fin 11, b ≤ i.val → l.val=i.val+1 → d l ∈ A l (Reentry.Paired.pending (d i))

theorem chainUpper (A : Fin 11 → Bool → Finset Mask) (w : Fin 11 → Mask → ℚ)
    (nn : ∀ b d, 0 ≤ w b d) (V : ℕ → Bool → ℚ) (last : ∀ u, 1 ≤ V 11 u)
    (step : ∀ (b : Fin 11) u,
      ∑ d ∈ A b u, w b d * V (b.val+1) (Reentry.Paired.pending d) ≤ V b.val u)
    (t b : ℕ) (count : b+t=11) (u : Bool) (S : Finset Pattern)
    (allowed : ∀ d ∈ S, continues A b u d)
    (unique : ∀ d ∈ S, ∀ e ∈ S, (∀ i : Fin 11, b ≤ i.val → d i = e i) → d=e) :
    ∑ d ∈ S, tailProduct w b d ≤ V b u := by
  induction t generalizing b u S with
  | zero =>
    have eq : b=11 := by omega
    subst b
    have small : S.card ≤ 1 := card_le_one.mpr fun d hd e he =>
      unique d hd e he (fun i h => by omega)
    have empty : univ.filter (fun i : Fin 11 => 11 ≤ i.val) = ∅ := by
      ext i
      simp [i.isLt]
    simp only [tailProduct,empty,prod_empty,sum_const,nsmul_eq_mul,mul_one]
    exact le_trans (by exact_mod_cast small : (S.card:ℚ) ≤ 1) (last u)
  | succ t ih =>
    let i : Fin 11 := ⟨b,by omega⟩
    have maps (d) (hd : d ∈ S) : d i ∈ A i u := (allowed d hd).1 i rfl
    rw [← sum_fiberwise_of_maps_to maps (tailProduct w b)]
    refine le_trans (sum_le_sum ?_) (step i u)
    intro m _
    let T := S.filter (fun d => d i=m)
    have sub (d) (hd : d ∈ T) : d ∈ S ∧ d i=m := mem_filter.mp hd
    have rest : ∀ d ∈ T, continues A (b+1) (Reentry.Paired.pending m) d := by
      intro d hd
      have h := (allowed d (sub d hd).1).2
      refine ⟨fun l hl => ?_,fun a l ha hl => h a l (by omega) hl⟩
      rw [← (sub d hd).2]
      exact h i l le_rfl hl
    have inj : ∀ d ∈ T, ∀ e ∈ T, (∀ a : Fin 11, b+1 ≤ a.val → d a=e a) → d=e := by
      intro d hd e he eq
      apply unique d (sub d hd).1 e (sub e he).1
      intro l hl
      by_cases g : l.val=b
      · rw [show l=i from Fin.ext g,(sub d hd).2,(sub e he).2]
      · exact eq l (by omega)
    have bound := ih (b+1) (by omega) _ T rest inj
    refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (nn i m))
    rw [mul_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro d hd
    exact (peel w i d).trans (by rw [(sub d hd).2])

#print axioms chainUpper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
