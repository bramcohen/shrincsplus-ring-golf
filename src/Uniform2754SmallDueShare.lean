import Uniform2754OrdinaryHistoryMarks
import Uniform2754SmallDueWindow
import Alias29ContactsPairShare
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11500
variable {H : Type} [Fintype H] [DecidableEq H]
  {b u : ℕ} {g : H → Status} {w : Window}
namespace Duty
structure LegalFits (b : ℕ) (g : H → Status) (w : Window) : Prop extends FullFits b g w where
  ready : History2754Arrival.domain b g
  marks : History2754Arrival.unique g

def rebuild (w : Window) (q a : ℕ) (F : Scalar) : Scalar :=
  fun i j next => F i j (fullStep w q a next.k next.tx)

theorem fullCompress (h : LegalFits b g w) (x : Bits 4) (i j : Bool) (p : Pick H)
    (v : weight g u b p ≠ 0) {F : Scalar} {L : Local H}
    (next : ∀ i j g v t,
      let W := fullStep w (Fintype.card H) (w.k+load p false+load p true) v t
      LegalFits (b+1) g W → L i j g ≤ F i j W) :
    panel g u b x L i j p ≤ oriented g u b x (rebuild w (Fintype.card H) (w.k+load p false+load p true) F) (clip w) i j p := by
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
    have t := f.fullTransition (actualFour y) h.toFullFits
    rw [moveCount h.reach f.idle,h.k] at t
    apply mul_le_mul_of_nonneg_left
    · exact mul_le_mul_of_nonneg_left (next _ _ _ _ _ ⟨t,History2754Arrival.next h.ready y,
        History2754Arrival.retainUnique (a:=l) h.ready h.marks y⟩) (nonnegAvg _)
    apply prod_nonneg
    intro j _
    unfold basePrice;split <;> positivity
  exact le_rfl


theorem fullShare {p : Pick H} (h : LegalFits b g w) (i j : Bool)
    (v : weight g u b p ≠ 0) (l : populationSize w.k (load p) ≤ Fintype.card H)
    {F : Scalar} {L : Local H}
    (next : ∀ i j g v t,
      let W := fullStep w (Fintype.card H) (w.k+load p false+load p true) v t
      LegalFits (b+1) g W → L i j g ≤ F i j W) :
    avg (fun x => panel g u b x L i j p) ≤
      shared u b (Fintype.card H) (clip w) i j (load p)
        (rebuild w (Fintype.card H) (w.k+load p false+load p true) F) := by
  rw [←sharedEq v (clipped h.toFullFits) l]
  exact avgMono (fun x => fullCompress h x i j p v next)
#print axioms fullShare
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
