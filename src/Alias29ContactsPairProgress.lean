import Alias29ContactsPairCarry
import Alias29ContactsPairCutRoot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11500
variable {H : Type} [Fintype H] [DecidableEq H]
  {b u : ℕ} {g : H → Status} {w : Window}
abbrev Scalar := Bool → Bool → Window → ℚ

def oriented (g : H → Status) (u b : ℕ) (x : Bits 4) (F : Scalar) (w : Window)
    (i j : Bool) (p : Pick H) :=
  ∑ d : Mask, let m := needMask i d
    base g u b (stencil b x) m
      (fun r z => avg (fun t => Masks.ind (matchesMask b d r z t)) *
        F (pending d) (paid j d) (advanceWindow w (Fintype.card H)
          (w.k+load p false+load p true) (stays r) (tagOf m r))) p /
            (radix b:ℚ)^Fintype.card H

theorem compress (h : Fits b g w) (x : Bits 4) (i j : Bool) (p : Pick H)
    (v : weight g u b p ≠ 0) {F : Scalar} {L : Local H}
    (next : ∀ i j g w, Fits (b+1) g w → L i j g ≤ F i j w) :
    panel g u b x L i j p ≤ oriented g u b x F w i j p := by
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
      ⟨h.reach,v,fun t => noIdle (y:=picked y t) (s:=g t) (u:=u) (f:=stencil b x)
        (l:=role l t) (List.get_mem ..),onlyFour y⟩
    have t := f.transition (actualFour y) h
    rw [moveCount h.reach f.idle,h.k] at t
    apply mul_le_mul_of_nonneg_left
    · exact mul_le_mul_of_nonneg_left (next _ _ _ _ t) (nonnegAvg _)
    apply prod_nonneg
    intro j _
    unfold basePrice;split <;> positivity
  exact le_rfl

def origin (k : ℕ) : Window := ⟨k,0,0,0,0,0,0⟩
theorem rootFits (K : Finset H) : Fits 0 (rootGroup K) (origin K.card) := by
  have a (j : H) : ageAt 0 (rootGroup K j) = if j∈K then 0 else 4 := by
    simp [rootGroup];split <;> rfl
  have z : atAge 0 (rootGroup K) 0 = K := by ext j;by_cases h : j∈K <;> simp [atAge,a,h]
  have e (n : ℕ) (l : 0<n) (u : n<4) : atAge 0 (rootGroup K) n=∅ := by
    ext j;simp [atAge,a];split <;> omega
  have f (n : ℕ) (l : 0<n) (u : n<4) : coveredBy 0 (rootGroup K) n 0 := by
    intro j h;rw [a] at h;split at h <;> omega
  refine ⟨Cut.initial _,by rw [z];rfl,?_,?_,?_,f 1 (by decide) (by decide),f 2 (by decide) (by decide),
    f 3 (by decide) (by decide),by norm_num [origin,within],by norm_num [origin,within],by norm_num [origin,within],?_⟩
  · rw [e _ (by decide) (by decide),card_empty];rfl
  · rw [e _ (by decide) (by decide),card_empty];rfl
  · rw [e _ (by decide) (by decide),card_empty];exact le_rfl
  exact card_le_univ _
#print axioms compress
#print axioms rootFits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
