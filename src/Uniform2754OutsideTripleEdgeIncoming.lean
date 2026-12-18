import Uniform2754OutsideTripleEdgeMoment
import Uniform2754HighSourceFamily
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Contacts Batch Finset Uniform2754.HighSource
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 21000

variable {k : Fin 3} {n i h : ℕ} {x : Ticket} {H : Fin n → Ticket → Prop}

/-- Physical event after removing complete realizations through size six. -/
def large (i h : ℕ) : Occurrence := fun k n a x =>
  whole i h k n a x ∧ ∀ xs, realization k x i h a xs → 7 ≤ xs.length

def tailRatio (n : ℕ) := (2*((n-7:ℕ):ℚ)+24)/2048

def patternSum (k : Fin 3) (n i h : ℕ) (hh : h ≤ 11) (x : Ticket) :=
  ∑ u ∈ ((Uniform2754.HighSource.menu k n i h hh x).filter (fun xs => 7 ≤ xs.length)).image Uniform2754.HighSource.code,
    Uniform2754.HighSource.sizeFactor u.route.length * (1/2:ℚ)^u.bits * tailRatio n ^ (u.degree-7)

/-- The shape menu depends on k,n,i,h and x. Only the seventh ordered
moment depends on the actual incoming history. -/
theorem incomingSeven (v : Incoming k n i x H) (hh : h ≤ 11) (last : i+h ≤ 44)
    (excess : ∑ a,max 0 (2048 * v.fee a - 2) ≤ 24) :
    probability (fun b => large i h k n b x ∧ history H b) ≤
      probability (history H) * orderedCost univ v.fee 7 * patternSum k n i h hh x := by
  let S := (Uniform2754.HighSource.menu k n i h hh x).filter (fun xs => 7 ≤ xs.length)
  unfold patternSum
  rw [mul_sum]
  apply bucketUnion _ _ (fitsPattern k x i S (history H))
  · intro b e
    obtain ⟨xs,m,z⟩ := inMenu k n i h hh x b e.1.1
    obtain ⟨_,_,_,_,c,_,w⟩ := menuValid k n i h hh x xs m
    have t := e.1.2 xs (replayShape (k:=k) (x:=x) (i:=i) (h:=h) (a:=c) w z)
    have q : xs ∈ S := mem_filter.mpr ⟨m,t⟩
    exact ⟨_,mem_image_of_mem _ q,e.2,xs,q,rfl,z⟩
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
  · obtain ⟨xs,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨m,t⟩ := mem_filter.mp hx
    obtain ⟨_,_,_,_,_,_,w⟩ := menuValid k n i h hh x xs m
    have b := shapeExtension w hh t v.fee v.nn excess
    refine le_trans (mul_le_mul_of_nonneg_left b (mul_nonneg nn (by positivity))) ?_
    unfold tailRatio
    simp only [Uniform2754.HighSource.code]
    exact le_of_eq (by ring)


theorem cluster (k : Fin 3) (n i h : ℕ) (hh : h≤11) (last : i+h≤44) {α : Type}
    (s : Ticket → Finset α) (F : Ticket → α → Fin n → Ticket → Prop)
    (v : ∀ x a, Incoming k n i x (F x a))
    (cover : ∀ x b, large i h k n b x → ∃ a ∈ s x, history (F x a) b)
    (excess : ∀ x, ∀ a ∈ s x, ∑ b,max 0 (2048 * (v x a).fee b - 2) ≤ 24) :
    occurrenceCost (large i h) k n ≤ Load.unitCap k * avg (fun x =>
      (∑ a ∈ s x, probability (history (F x a)) * orderedCost univ (v x a).fee 7) *
        patternSum k n i h hh x) := by
  simp_rw [sum_mul]
  apply casesCost k n _ s (fun x a b => large i h k n b x ∧ history (F x a) b)
  · intro x b e
    obtain ⟨a,m,g⟩ := cover x b e
    exact ⟨a,m,e,g⟩
  exact fun x a m => incomingSeven (v x a) hh last (excess x a m)

#print axioms cluster
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
