import Uniform2754ChainPrefixProofFineCost
import Uniform2754ChainPrefixProofSplit
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Coarse
variable {u b : ℕ} {g : Fin n → Status} {w : Window}

theorem detail (i j : Bool) (h : Tracks b g w) {F : Scalar} {L : Local (Fin n)}
    (next : ∀ i j g w, Tracks (b+1) g w → L i j g ≤ F i j w)
    (p : Pick (Fin n)) (e : weight g u b p ≠ 0) :
    avg (fun x => Mixed.wholePanel g u b x L i j p) ≤
      localPrice u b n w i j F (load p false) (load p true) := by
  have eq : (fun d : Bool => if d then load p true else load p false) = load p := by
    funext d;cases d <;> rfl
  rw [localPrice,eq]
  have norm (x : Bits 4) : Mixed.wholeRow u b n w i j F x (load p) =
      Mixed.wholeRow u b (Fintype.card (Fin n)) w i j F x (load p) := by rw [Fintype.card_fin]
  simp_rw [norm]
  refine le_trans (avgMono fun x => ?_) (le_max_right ..)
  refine (Mixed.wholeCompress h x i j p e next).trans (le_of_eq ?_)
  unfold Mixed.wholeRow Mixed.wholeOriented
  refine sum_congr rfl fun d _ => ?_
  dsimp only
  exact congrArg (· / _) (Mixed.wholeRead d (fun t s => F (pending d) (paid j d)
    (Mixed.move w (Fintype.card (Fin n)) (w.k+load p false+load p true) s t)) h e)

theorem switched (hu : Width u) (hb : b<11) (h : Tracks b g w)
    (r : ℕ) (lo : w.x+w.y+w.z ≤ r) (hi : r ≤ n-w.k)
    (cut : ℕ) (i j : Bool) (L : Local (Fin n))
    (F G : ℕ → ℕ → ℚ) (nf : ∀ a t, 0 ≤ F a t) (ng : ∀ a t, 0 ≤ G a t)
    (fine : ∀ p : Pick (Fin n), weight g u b p ≠ 0 → load p false + load p true < cut →
      avg (fun x => Mixed.wholePanel g u b x L i j p) ≤ F (load p false) (load p true))
    (coarse : ∀ p : Pick (Fin n), weight g u b p ≠ 0 → cut ≤ load p false + load p true →
      avg (fun x => Mixed.wholePanel g u b x L i j p) ≤ G (load p false) (load p true)) :
    avg (fun x => linear u b x best L i j g) ≤
      schedule (Fine.grid n u b w) (stopAt cut F) 0 0 +
      schedule (grid n u b w.k r) (fromCut cut G) 0 0 := by
  rw [Mixed.wholeMean]
  let T := fun a t : ℕ => if a+t < cut then F a t else G a t
  have nt (a t) : 0 ≤ T a t := by unfold T;split;exact nf ..;exact ng ..
  have cap (a t) (ht : cut ≤ a+t) : T a t ≤ G a t := by simp [T,not_lt.mpr ht]
  have z : stopAt cut T = stopAt cut F := by funext a t;by_cases hlt : a+t < cut <;> simp [stopAt,T,hlt]
  have up := splitPrice hu hb h r lo hi cut T G nt cap
  rw [z] at up
  apply le_trans _ up
  apply sum_le_sum
  intro p _
  by_cases e : weight g u b p=0
  · simp [e]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => rateNonneg ..)
  unfold T
  split
  · exact fine p e (by assumption)
  exact coarse p e (by omega)

#print axioms switched
end Mixed.Coarse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
