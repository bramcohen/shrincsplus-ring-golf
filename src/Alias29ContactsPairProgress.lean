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
#print axioms rootFits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
