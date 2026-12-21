import Uniform2754LatePrefixCut

/-! The old busy lanes supply independent bits. All changes outside
the busy and newly activated lanes have unit likelihood ratio. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

theorem busy_cut (z : LocalFacts k t u μ p D w)
    (hit : i ∈ busy k w.x w.y w.tr t) :
    w.cut k t u.H i = fun a => u.H i a ∧ Event.turn a t = Event.turn (w.y i) t := by
  have mem : i ∈ touched k w.x w.y w.tr t := mem_union_left _ hit
  funext a
  rw [Sample.cut,if_pos mem]
  exact propext (and_congr_left fun _ => ⟨And.left,fun h => ⟨h,z.fixed.lane i hit a h⟩⟩)

theorem cut_factor {A : Finset (Fin n)} (old new : Conditions n) (g : Fin n → ℚ)
    (off : ∀ i ∉ A, new i = old i)
    (on : ∀ i ∈ A, probability (new i) ≤ probability (old i) * g i) :
    probability (history new) ≤ probability (history old) * ∏ i ∈ A, g i := by
  rw [historyProb,historyProb,←prod_sdiff (subset_univ A),
    ←prod_sdiff (subset_univ A) (f:=fun i => probability (old i)),mul_assoc]
  have e : ∏ i ∈ univ \ A, probability (new i) = ∏ i ∈ univ \ A, probability (old i) := by
    apply prod_congr rfl
    intro i hi
    rw [off i (mem_sdiff.mp hi).2]
  rw [e,←prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => probNN _) on)
    (prod_nonneg fun _ _ => probNN _)

theorem cut_probability (z : Stable k q t u μ p D) (hw : w.hit q t u) (h : w.legal k)
    (hi : t < 46) (g : Fin n → ℚ)
    (on : ∀ i ∈ newUses w.tr t, probability (w.cut k t u.H i) ≤ probability (u.H i) * g i) :
    probability (history (w.cut k t u.H)) ≤ probability (history u.H) *
      ((1/2)^(busy k w.x w.y w.tr t).card * ∏ i ∈ newUses w.tr t, g i) := by
  let A := busy k w.x w.y w.tr t
  let B := newUses w.tr t
  let f : Fin n → ℚ := fun i => if i ∈ A then 1/2 else g i
  have legal : Legal k w.x w.y w.tr := h
  have dis : Disjoint A B := disjoint_left.mpr fun i a b => legal.inactive b a
  have eq : ∏ i ∈ A ∪ B, f i = (1/2)^A.card * ∏ i ∈ B, g i := by
    rw [prod_union dis]
    congr 1
    · rw [←prod_const]
      exact prod_congr rfl fun _ m => if_pos m
    · exact prod_congr rfl fun _ m => if_neg (legal.inactive m)
  rw [←eq]
  apply cut_factor _ _ _ (fun _ off => cut_off off)
  intro i mem
  rcases mem_union.mp mem with a|b
  · rw [busy_cut (z.localFacts w hw) a,turnExact (z.lanes i) hi]
    simp [f,A,a]
  · simpa [f,A,legal.inactive b] using on i b

#print axioms cut_probability
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
