import Uniform2754ChainPrefixProofShift
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 11000

variable {n : ℕ}
  (g : (Fin n) → Status) (u b : ℕ) (f : Fin 4 → Bool)
  (m : Mask) (V : ((Fin n) → Choice) → ((Fin n) → Fin (radix b)) → ℚ)

def wholeBase (p : Pick (Fin n)) :=
  ∑ a : Labeling m (Fin n), ∑ i : Choices g u b f (role a), ∑ z,
    let r := picked i
    if p=pickBand g r then (∏ j, basePrice (r j) (best r j)) * V r z else 0

theorem wholeFactor (r : (Fin n) → Choice) (z : (Fin n) → Fin (radix b)) :
    (∏ j, cost (g j) u b (best r j) (r j)) * V r z =
      ∑ p, weight g u b p * (if p=pickBand g r then
        (∏ j, basePrice (r j) (best r j)) * V r z else 0) := by
  simp only [chooseBand,prod_mul_distrib,weight,pickBand,←mul_assoc,mul_ite,mul_zero,sum_ite_eq',
    sum_ite_eq,mem_univ,if_true]

theorem wholeSelection :
    jointSum g u b f m best V = ∑ p, weight g u b p * wholeBase g u b f m V p := by
  unfold jointSum wholeBase
  simp only [wholeFactor g u b V,mul_sum]
  conv_lhs =>
    arg 2;ext a
    arg 2;ext i
    rw [sum_comm]
  conv_lhs =>
    arg 2;ext a
    rw [sum_comm]
  rw [sum_comm]

def wholePanel (x : Bits 4) (F : Local (Fin n)) (i j : Bool) (p : Pick (Fin n)) :=
  ∑ d : Mask, wholeBase g u b (stencil b x) (needMask i d)
    (quoteWord b d (F (pending d) (paid j d)) g best) p / (radix b:ℚ)^Fintype.card (Fin n)

theorem wholeMean (F : Local (Fin n)) (i j : Bool) :
    avg (fun x => linear u b x best F i j g) =
      ∑ p, weight g u b p * avg (fun x => wholePanel g u b x F i j p) := by
  unfold wholePanel linear advanceFee
  simp_rw [wholeSelection,sum_div,mul_div_assoc,avgSeries,avgTimes]
  rw [sum_comm];simp_rw [mul_sum]

section
variable {b u : ℕ} {g : (Fin n) → Status} {w : Window}
def wholeOriented (g : (Fin n) → Status) (u b : ℕ) (x : Bits 4) (F : Scalar) (w : Window)
    (i j : Bool) (p : Pick (Fin n)) :=
  ∑ d : Mask, let m := needMask i d
    wholeBase g u b (stencil b x) m
      (fun r z => avg (fun t => Masks.ind (matchesMask b d r z t)) *
        F (pending d) (paid j d) (move w (Fintype.card (Fin n))
          (w.k+load p false+load p true) (stays r) (codeOf r))) p /
            (radix b:ℚ)^Fintype.card (Fin n)

theorem wholeCompress (h : Tracks b g w) (x : Bits 4) (i j : Bool) (p : Pick (Fin n))
    (v : weight g u b p ≠ 0) {F : Scalar} {L : Local (Fin n)}
    (next : ∀ i j g w, Tracks (b+1) g w → L i j g ≤ F i j w) :
    wholePanel g u b x L i j p ≤ wholeOriented g u b x F w i j p := by
  apply sum_le_sum
  intro d _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro l _
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro z _
  simp only [quoteWord]
  split
  · rename_i e
    subst p
    have f : Flow b u g (picked y) :=
      ⟨h.reach.1,v,fun t => noIdle (y:=picked y t) (s:=g t) (u:=u) (f:=stencil b x)
        (l:=role l t) (List.get_mem ..),onlyFour y⟩
    have t := shiftWindow f h
    rw [moveCount h.reach.1 f.idle,h.k] at t
    apply mul_le_mul_of_nonneg_left
    · exact mul_le_mul_of_nonneg_left (next _ _ _ _ t) (nonnegAvg _)
    apply prod_nonneg
    intro j _
    unfold basePrice;split <;> positivity
  exact le_rfl


end
#print axioms wholeCompress
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed

