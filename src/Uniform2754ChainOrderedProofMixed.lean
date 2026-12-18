import Uniform2754ChainOrderedProofFresh
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)


theorem mixedSlot (c : Clock xs) (B : Bool) (S F : Finset (Fin n)) (D T : Fin n → ℕ)
    (Y : Fin n → Site) (R : Fin n → ℚ) (hh : h ≤ 11) (last : j+h ≤ 45)
    (hb : Reentry.Uniform2754.HighSource.history v.H b) (e : realization k x j h b xs)
    (ok : ∀ a ∈ S, a ∈ owners xs ∧ c.start a ≤ D a ∧ j+1+D a ≤ T a ∧ T a ≤ 46)
    (extra : ∀ a ∈ F, a ∉ owners xs ∧ begins v a ≤ T a ∧ T a ≤ 46 ∧ bill v a (T a) ≤ R a) :
    probability (slot v c B (S ∪ F) T Y) ≤
      probability (Reentry.Uniform2754.HighSource.history v.H) * Reentry.Uniform2754.HighSource.sizeFactor xs.length *
      (∏ a ∈ owners xs, v.unit a) * (1/2) * ((∏ a ∈ S, recent c D a) * ∏ a ∈ F, R a) := by
  let P := fun a y => (Event.path k y).site (T a)=Y a
  let rate := fun a => if a ∈ S then recent c D a else R a
  have sep : Disjoint S F := disjoint_left.mpr fun a u v' => (extra a v').1 (ok a u).1
  have eq : ((∏ a ∈ S, recent c D a) * ∏ a ∈ F, R a) = ∏ a ∈ S ∪ F, rate a := by
    rw [prod_union sep]
    exact congrArg₂ (· * ·) (prod_congr rfl (fun a ha => (if_pos ha).symm))
      (prod_congr rfl (fun a ha => (if_neg (disjoint_right.mp sep ha)).symm))
  rw [eq]
  have nn (a : Fin n) (m : a ∈ S ∪ F) : 0 ≤ rate a := by
    unfold rate
    split
    · unfold recent; positivity
    · exact le_trans (by unfold bill; positivity) (extra a ((mem_union.mp m).resolve_left ‹_›)).2.2.2
  have each (a : Fin n) (m : a ∈ S ∪ F) :
      probability (fun y => issued v c B a y ∧ P a y) ≤
      probability (issued v c B a) * rate a := by
    unfold rate
    split
    · obtain ⟨_,l,u,t⟩ := ok a ‹_›
      apply le_trans (pointAfter (issuedFree v c B e last a) (by omega) t (Y a))
      apply mul_le_mul_of_nonneg_left _ (probNN _)
      unfold recent
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · obtain ⟨old,lo,hi,p⟩ := extra a ((mem_union.mp m).resolve_left ‹_›)
      exact (freshPoint v c B a old (T a) (Y a) hi lo).trans
        (mul_le_mul_of_nonneg_left p (probNN _))
  refine le_trans ?_ ((historyHit _ _ (Subset.refl _) _ P _ each).trans
    (mul_le_mul_of_nonneg_right ((issuedHalf v c B e last).trans
      (mul_le_mul_of_nonneg_right (markedBound v hh (by omega) hb e) (by norm_num)))
      (prod_nonneg nn)))
  apply probMono
  intro X u
  refine ⟨u.1,?_⟩
  intro i hi
  have add (Q : Fin n → Ticket → Prop) (w : Q i (X i)) : i ∈ liveSet (S ∪ F) Q X :=
    mem_filter.mpr ⟨hi,w⟩
  exact add P (u.2 i hi)
#print axioms mixedSlot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
