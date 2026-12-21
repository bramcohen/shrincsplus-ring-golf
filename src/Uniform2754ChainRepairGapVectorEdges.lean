import Uniform2754ChainRepairGapVectorPairs

/-! A scalar product bound for all legal alias choices of a short layout. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Grouped
open Finset
open scoped Classical
noncomputable section
variable {a : Shape} {w : Finset Spot} {P : Spot → ℚ}

def targets (a : Shape) :=
  a.marks.toFinset.filter fun t => t.1 = 10 ∧ t.2 ≠ 512

def edgeMax (P : Spot → ℚ) (t : Spot) :=
  if t.1 < 10 ∧ (t.2 = 0 ∨ t.2 = _root_.Short2755.Primary.RootGame.Alias29.Geometry.size t.1)
    then max (P t) ((1/2:ℚ)^(10-t.1)) else P t

def singleFee (P : Spot → ℚ) (t : Spot) :=
  (if t.1 = 10 ∧ t.2 ≠ 512 then (2:ℚ) else 1) * edgeMax P t

theorem edgeMax_ge (P : Spot → ℚ) (t : Spot) : P t ≤ edgeMax P t := by
  unfold edgeMax
  split
  · exact le_max_left ..
  exact le_rfl

theorem matchCount (a : Shape) : (matchesFor a).card ≤ 2^(targets a).card := by
  rw [← card_powerset]
  apply card_le_card
  intro w hw
  have ok := (mem_filter.mp hw).2
  apply mem_powerset.mpr
  intro z hz
  obtain ⟨h,_,_,edge⟩ := ok.2.2 z hz
  refine mem_filter.mpr ⟨ok.1 hz,h,?_⟩
  rcases edge with x|x <;> omega

theorem oneMatch (nd : a.marks.Nodup) (ok : GapEdges.legal a.marks w)
    (np : ∀ t, 0 ≤ P t) :
    aliasWeight a w * ((GapEdges.survivors a.marks w).map P).prod ≤
      ∏ t ∈ a.marks.toFinset, edgeMax P t := by
  let S := GapEdges.sources a.marks w
  have sub : S ⊆ a.marks.toFinset := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact List.mem_toFinset.mpr (ok.2.2 z hz).2.1
  have e : (GapEdges.survivors a.marks w).toFinset = a.marks.toFinset \ S := by
    ext t
    simp [GapEdges.survivors,S]
  have src : aliasWeight a w ≤ ∏ t ∈ S, edgeMax P t := by
    unfold aliasWeight S GapEdges.sources
    rw [← prod_pow_eq_pow_sum,prod_image ok.2.1]
    refine prod_le_prod (fun _ _ => by positivity) fun z hz => ?_
    obtain ⟨lt,side⟩ := (ok.2.2 z hz).2.2
    rw [edgeMax,if_pos ⟨lt,side.imp And.left And.left⟩]
    exact le_max_right ..
  rw [← List.prod_toFinset _ (show (GapEdges.survivors a.marks w).Nodup from nd.filter _),
    e,← prod_sdiff sub,mul_comm (aliasWeight a w)]
  exact mul_le_mul (prod_le_prod (fun t _ => np t) (fun t _ => edgeMax_ge P t)) src
    (by unfold aliasWeight; positivity) (prod_nonneg fun t _ => (np t).trans (edgeMax_ge P t))

theorem scalarMatches (nd : a.marks.Nodup) (np : ∀ t, 0 ≤ P t) :
    (∑ w ∈ matchesFor a, aliasWeight a w * ((GapEdges.survivors a.marks w).map P).prod) ≤
      (a.marks.map (singleFee P)).prod := by
  have nn : 0 ≤ ∏ t ∈ a.marks.toFinset, edgeMax P t :=
    prod_nonneg fun t _ => (np t).trans (edgeMax_ge P t)
  refine le_trans (sum_le_sum fun w hw => oneMatch nd (mem_filter.mp hw).2 np) ?_
  rw [sum_const,nsmul_eq_mul,← List.prod_toFinset _ nd]
  unfold singleFee
  rw [prod_mul_distrib,← prod_filter,prod_const]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast matchCount a) nn

#print axioms matchCount
#print axioms oneMatch
#print axioms scalarMatches
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Grouped
