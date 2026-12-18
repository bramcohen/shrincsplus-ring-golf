import Alias29ContactsPairSweep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Finset Contacts Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {H X : Type} [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X]
  {u : ℕ} (p : X → Path) (key : X → Fin u) (w : Path)
  (v : Word44) (U : (H → X) → Terms)
def rootGroup (K : Finset H) (j : H) : Status := if j ∈ K then .centered else .pending
omit [Fintype H] [DecidableEq X] in
theorem rootHistory (hu : Width u) (auth : Authentic p key) (K : Finset H) (j : H) :
    History p key w (rootSet p w K j) 0 (rootMass u K j) (rootGroup K j) := by
  have c (x) (hx : x ∈ rootSet p w K j) := (mem_filter.mp hx).2
  by_cases h : j ∈ K
  · rw [rootGroup,rootMass,if_pos h,if_pos h]
    refine ⟨fun x hx => iff_of_true ((c x hx).mpr h) rfl,?_⟩
    apply injectionSparse
    intro x hx y hy _ d
    apply auth.2 _ _ _ d
    apply Fin.ext
    rw [←auth.1,←auth.1,(c x hx).mpr h,(c y hy).mpr h]
  rw [rootGroup,rootMass,if_neg h,if_neg h]
  have nz : ((u-1:ℕ):ℚ) ≠ 0 := by rcases hu with rfl|rfl|rfl <;> norm_num
  refine ⟨fun x hx => iff_of_false (mt (c x hx).mp h) Bool.false_ne_true,?_,
    fun x hx => ⟨mt (c x hx).mp h,auth.1 x⟩⟩
  rw [mul_div_cancel_left₀ _ nz]
  exact injectionSparse p fun x _ y _ => auth.2 x y


def numerator (u : ℕ) (seen : Bool) (Q : Quotes H) :=
  ∑ K : Finset H, (((u-1:ℕ):ℚ)^(Fintype.card H-K.card)) * Q 0 false seen (rootGroup K)

theorem fixedRoot (hu : Width u) (hw : (w.site 0).val < u) (auth : Authentic p key)
    (seen : Bool) {mark : Marks H} {Q : Quotes H} (q : QuoteBound u w mark Q) :
    (∑ a : H → X, price w 11 false seen (p ∘ a)) ≤
      (2:ℚ)^(44*Fintype.card H) * numerator u seen Q := by
  let A := fun K : Finset H => Fintype.piFinset (rootSet p w K)
  have cover : ∀ a ∈ univ, ∃ K, a ∈ A K := by
    intro a _
    refine ⟨univ.filter (fun j => (p (a j)).site 0=w.site 0),?_⟩
    simp [A,rootSet,Fintype.mem_piFinset]
  refine (splitSum _ _ cover (fun a => price w 11 false seen (p ∘ a))
    (fun a => pricePos w 11 false seen (p ∘ a))).trans ?_
  rw [numerator,mul_sum]
  apply sum_le_sum
  intro K _
  have e := sweep (p:=p) (key:=key) hu hw q 11 (by decide) false seen
    _ _ _ (fun _ x _ => by rw [auth.1];exact (key x).isLt) (rootHistory p key w hu auth K)
  rw [exactRoot,mul_assoc] at e
  exact e

theorem rootMean (hu : Width u) (hw : (w.site 0).val < u) (auth : Authentic p key)
    (card : Fintype.card X = u * 2^44) (seen : Bool)
    {mark : Marks H} {Q : Quotes H} (q : QuoteBound u w mark Q) :
    avg (fun a : H → X => price w 11 false seen (p ∘ a)) ≤
      numerator u seen Q / (u:ℚ)^Fintype.card H := by
  rw [avg,Fintype.card_fun,card,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      mul_pow,←pow_mul]
  apply le_trans (div_le_div_of_nonneg_right (fixedRoot p key w hu hw auth seen q) (by positivity))
  rw [mul_comm ((u:ℚ)^_),mul_div_mul_left _ _ (by positivity)]

#print axioms rootMean
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
