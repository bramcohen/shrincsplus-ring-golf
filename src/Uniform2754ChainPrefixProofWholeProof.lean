import Uniform2754ChainPrefixProofBlend
import Uniform2754ChainPrefixProofTrim
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed
variable {b u : ℕ} {g : Fin n → Status} {w : Window} {m : Mask} {p : Pick (Fin n)} {f : Bits 4}

theorem wholeRead (d : Mask) (V : ℕ → ℕ → ℚ) (h : Tracks b g w)
    (v : weight g u b p ≠ 0) :
    wholeBase g u b f m (fun r z => avg (fun t => Masks.ind (matchesMask b d r z t)) *
      V (codeOf r) (stays r)) p =
      resolve m (fun a t => readPrice (Fintype.card (Fin n)) b
        (matrixPower u b (Fintype.card (Fin n)) w.k (load p) m f a d) (V t)) := by
  rw [peel g u b f m p (fun c r z => avg (fun t => Masks.ind (matchesMask b d r z t)) *
    V c (stays r))]
  apply congrArg (resolve m)
  funext a t
  exact sumEq v h.small m f a d (V t)

def wholeRow (u b q : ℕ) (w : Window) (i j : Bool) (F : Scalar) (x : Bits 4) (n : Bool → ℕ) :=
  ∑ d : Mask, let m := needMask i d
    resolve m (fun a t => readPrice q b (matrixPower u b q w.k n m (stencil b x) a d)
      (fun s => F (pending d) (paid j d) (move w q (w.k+n false+n true) s t))) /
        (radix b:ℚ)^q

theorem wholeStep (i j : Bool) (h : Tracks b g w) {F : Scalar} {L : Local (Fin n)}
    (next : ∀ i j g w, Tracks (b+1) g w → L i j g ≤ F i j w) :
    avg (fun x => linear u b x best L i j g) ≤
      ∑ p,weight g u b p * avg (fun x => wholeRow u b (Fintype.card (Fin n)) w i j F x (load p)) := by
  rw [wholeMean]
  apply sum_le_sum
  intro p _
  by_cases e : weight g u b p=0
  · simp [e]
  refine mul_le_mul_of_nonneg_left (avgMono fun x => ?_)
    (prod_nonneg fun _ _ => rateNonneg ..)
  refine (wholeCompress h x i j p e next).trans (le_of_eq ?_)
  unfold wholeRow wholeOriented
  refine sum_congr rfl fun d _ => ?_
  dsimp only
  exact congrArg (· / _) (wholeRead d (fun t s => F (pending d) (paid j d)
    (move w (Fintype.card (Fin n)) (w.k+load p false+load p true) s t)) h e)
#print axioms wholeStep
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
