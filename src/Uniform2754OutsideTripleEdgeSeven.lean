import Uniform2754OutsideTripleEdgeTailPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Contacts Batch Finset Uniform2754.HighSource
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 21000

variable {k : Fin 3} {n i h : ℕ} {x : Ticket} {H : Fin n → Ticket → Prop}


def shortPart (k : Fin 3) (x : Ticket) (i h : ℕ) (hh : h≤11)
    (H : Fin n → Ticket → Prop) (b : Bucket n) :=
  history H b ∧ ∃ xs ∈ Uniform2754.HighSource.menu k n i h hh x, 7≤xs.length ∧ xs.length≤11 ∧
    shape k (Event.path k x) i xs b

theorem shortPrice (v : Incoming k n i x H) (ht : h=10 ∨ h=11) (hh : h ≤ 11) (last : i+h ≤ 44)
    (excess : ∑ a,max 0 (2048 * v.fee a - 2) ≤ 24) :
    probability (shortPart k x i h hh H) ≤
      probability (history H) * orderedCost univ v.fee 7 * shapesThrough n limits := by
  let S := (Uniform2754.HighSource.menu k n i h hh x).filter (fun xs => 7 ≤ xs.length)
  let T := (S.image Uniform2754.HighSource.code).filter (fun u => u.route.length ≤ 11)
  have a : ∑ u∈T, pricePattern n u ≤ shapesThrough n limits := by
    have p := routeBound k n i h hh x limits (limitCard ht)
    change (∑ u∈S.image Uniform2754.HighSource.code, pricePattern n u) ≤ _ at p
    rw [←sum_filter_add_sum_filter_not _ (fun u => u.route.length ≤ 11)] at p
    exact le_of_add_le_add_right p
  have pos : 0 ≤ orderedCost univ v.fee 7 := by
    rw [orderedCost,subsetCost]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => prod_nonneg (fun a _ => v.nn a))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a (mul_nonneg (probNN _) pos))
  rw [mul_sum]
  apply bucketUnion _ _ (fitsPattern k x i S (history H))
  · rintro b ⟨g,xs,m,t,l,z⟩
    have q : xs ∈ S := mem_filter.mpr ⟨m,t⟩
    have f : Uniform2754.HighSource.code xs ∈ T := mem_filter.mpr
      ⟨mem_image_of_mem _ q,by simpa only [Uniform2754.HighSource.code,List.length_map] using l⟩
    exact ⟨_,f,g,xs,q,rfl,z⟩
  intro u hu
  have nn : 0 ≤ probability (history H) * Uniform2754.HighSource.sizeFactor u.route.length := by
    apply mul_nonneg (probNN _)
    unfold Uniform2754.HighSource.sizeFactor
    split <;> norm_num
  have z : probability (fitsPattern k x i S (history H) u) ≤
      probability (history H) * Uniform2754.HighSource.sizeFactor u.route.length * (1/2:ℚ)^u.bits *
      orderedCost univ v.fee u.degree := by
    apply patternPrice k x i S _ u v.fee _ v.nn nn
    intro xs m q
    subst u
    simpa only [Uniform2754.HighSource.code,List.length_map] using v.individual hh last xs (mem_filter.mp m).1
  apply z.trans
  · obtain ⟨xs,hx,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
    obtain ⟨m,t⟩ := mem_filter.mp hx
    obtain ⟨_,_,_,_,_,_,w⟩ := menuValid k n i h hh x xs m
    have b := shapeExtension w hh t v.fee v.nn excess
    refine le_trans (mul_le_mul_of_nonneg_left b (mul_nonneg nn (by positivity))) ?_
    unfold pricePattern tailRatio
    simp only [Uniform2754.HighSource.code]
    exact le_of_eq (by ring)



def majorant (n : ℕ) := shapesThrough n limits + tailBill n

theorem quoteSeven (v : Incoming k n i x H) (ht : h=10 ∨ h=11) (last : i+h ≤ 44)
    (excess : ∑ a,max 0 (2048 * v.fee a - 2) ≤ 24) :
    probability (fun b => large i h k n b x ∧ history H b) ≤
      probability (history H) * orderedCost univ v.fee 7 * majorant n := by
  have hh : h≤11 := by omega
  rw [majorant,mul_add]
  refine orPrice ?_ (shortPrice v ht hh last excess) (tailPrice v ht last excess)
  intro b e
  obtain ⟨xs,m,z⟩ := inMenu k n i h hh x b e.1.1
  obtain ⟨_,_,_,_,c,_,w⟩ := menuValid k n i h hh x xs m
  have p := replayShape (k:=k) (x:=x) (i:=i) (h:=h) (a:=c) w z
  have t := e.1.2 xs p
  rcases le_or_gt xs.length 11 with l|l
  · exact Or.inl ⟨e.2,xs,m,t,l,z⟩
  exact Or.inr ⟨e.2,xs,p,z,l⟩

theorem clusterSeven (k : Fin 3) (n i h : ℕ) (ht : h=10 ∨ h=11) (last : i+h≤44) {α : Type}
    (s : Ticket → Finset α) (F : Ticket → α → Fin n → Ticket → Prop)
    (v : ∀ x a, Incoming k n i x (F x a))
    (cover : ∀ x b, large i h k n b x → ∃ a ∈ s x, history (F x a) b)
    (excess : ∀ x, ∀ a ∈ s x, ∑ b,max 0 (2048 * (v x a).fee b - 2) ≤ 24) :
    occurrenceCost (large i h) k n ≤ Load.unitCap k * avg (fun x =>
      (∑ a ∈ s x, probability (history (F x a)) * orderedCost univ (v x a).fee 7) *
        majorant n) := by
  simp_rw [sum_mul]
  apply casesCost k n _ s (fun x a b => large i h k n b x ∧ history (F x a) b)
  · intro x b e
    obtain ⟨a,m,g⟩ := cover x b e
    exact ⟨a,m,e,g⟩
  exact fun x a m => quoteSeven (v x a) ht last (excess x a m)

#print axioms clusterSeven
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
