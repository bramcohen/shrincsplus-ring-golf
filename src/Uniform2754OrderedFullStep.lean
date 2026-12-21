import Uniform2754OrderedFullTag
import Uniform2754ChainPrefixProofWholeProof
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed
variable {b u : ℕ} {g : Fin n → Status} {w : Window} {m : Mask} {p : Pick (Fin n)} {f : Bits 4}

theorem fullCompress (h : Tracks b g w) (x : Bits 4) (i j : Bool) (p : Pick (Fin n))
    (v : weight g u b p ≠ 0) {F : Scalar} {L : Local (Fin n)}
    (next : ∀ i j g w, Tracks (b+1) g w → FullTag (b+1) g w → L i j g ≤ F i j w) :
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
    have tag := full_shift f w
    rw [moveCount h.reach.1 f.idle,h.k] at t tag
    apply mul_le_mul_of_nonneg_left
    · exact mul_le_mul_of_nonneg_left (next _ _ _ _ t tag) (nonnegAvg _)
    apply prod_nonneg
    intro j _
    unfold basePrice;split <;> positivity
  exact le_rfl

theorem fullStep (i j : Bool) (h : Tracks b g w) {F : Scalar} {L : Local (Fin n)}
    (next : ∀ i j g w, Tracks (b+1) g w → FullTag (b+1) g w → L i j g ≤ F i j w) :
    avg (fun x => linear u b x best L i j g) ≤
      ∑ p,weight g u b p * avg (fun x => wholeRow u b (Fintype.card (Fin n)) w i j F x (load p)) := by
  rw [wholeMean]
  apply sum_le_sum
  intro p _
  by_cases e : weight g u b p=0
  · simp [e]
  refine mul_le_mul_of_nonneg_left (avgMono fun x => ?_)
    (prod_nonneg fun _ _ => rateNonneg ..)
  refine (fullCompress h x i j p e next).trans (le_of_eq ?_)
  unfold wholeRow wholeOriented
  refine sum_congr rfl fun d _ => ?_
  dsimp only
  exact congrArg (· / _) (wholeRead d (fun t s => F (pending d) (paid j d)
    (move w (Fintype.card (Fin n)) (w.k+load p false+load p true) s t)) h e)
#print axioms fullStep
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
