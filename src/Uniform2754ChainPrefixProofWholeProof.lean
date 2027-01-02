import Uniform2754ChainPrefixProofMixed
import Uniform2754ChainRepairGapClipGrow
import Uniform2754ChainPrefixProofRaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed
variable {b u : ℕ} {g : Fin n → Status} {w : Window}

def normTag (x t : ℕ) := if x = 0 then 0 else t

def restrictWindow (w : Window) : Window := { trim w with
    tx := normTag w.x w.tx, ty := normTag w.y w.ty, tz := normTag w.z w.tz }

theorem Tracks.small (d : Tracks b g w) : Fits b g (restrictWindow w) := by
  have t (a i : ℕ) (h : i ≤ 2) : within (min 4 a) (normTag a i) := by
    unfold within normTag
    split <;> omega
  have e (a x i) (h : (atAge b g a).card ≤ x) (cov : coveredBy b g a i) :
      coveredBy b g a (normTag x i) := by
    intro j hj
    have c : 0 < (atAge b g a).card := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    rw [normTag,if_neg (by omega)]
    exact cov j hj
  refine ⟨d.reach.1,d.k,?_,?_,?_,e _ _ _ d.x.le d.tx,e _ _ _ d.y.le d.ty,e _ _ _ d.z d.tz,
    t _ _ d.capX,t _ _ d.capY,t _ _ d.capZ,?_⟩
  · rw [d.x];rfl
  · rw [d.y];rfl
  · exact min_le_min le_rfl d.z
  have := d.size
  simp only [restrictWindow,trim];omega

end Mixed
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed
variable {g : Fin n → Status} {u b : ℕ} {m : Mask} {f : Bits 4}

def resolve (m : Mask) (k : Bool → ℕ → ℚ) :=
  if m.Nonempty then k false 2 / 4 else k true 0 + (k false 1-k true 1)/2

theorem bill {a : Labeling m (Fin n)} (x : Choices g u b f (role a)) (p : Pick (Fin n))
    (F : ℕ → ℚ) :
    (if p=pickBand g (picked x) then
      (∏ j, basePrice (picked x j) (best (picked x) j)) * F (codeOf (picked x)) else 0) =
      resolve m (fun v h => rawProd g p (picked x) v * F h) := by
  by_cases h : m.Nonempty
  · have ht := (actualFour x).mpr h
    have eq : best (picked x) = mark4 (picked x) := by
      funext j;simp [best,mark4,ht]
    have t := deferral g m x
    rw [eq,resolve,if_pos h,rawNormal,t,codeOf,if_pos ht]
    simp only [discount,if_pos h]
    split <;> ring
  · have ht := mt (actualFour x).mp h
    have eq : best (picked x) = defer (picked x) := by
      funext j;simp [best,defer,ht]
    rw [eq,show codeOf (picked x) = tagOf m (picked x) by simp [codeOf,tagOf,h,ht],rawBlend x F p]
    simp only [blend,resolve,if_neg h]
    ring

theorem peel (g : Fin n → Status) (u b : ℕ) (f : Bits 4) (m : Mask) (p : Pick (Fin n))
    (F : ℕ → (Fin n → Choice) → (Fin n → Fin (radix b)) → ℚ) :
    wholeBase g u b f m (fun r z => F (codeOf r) r z) p =
      resolve m (fun v h => sumRaw g u b f m p v (F h)) := by
  unfold wholeBase sumRaw resolve
  split <;> rename_i h <;> simp only [sum_div,←sum_add_distrib,←sum_sub_distrib]
  all_goals
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro z _
    rw [bill i p (fun t => F t (picked i) z),resolve]
    simp only [h,↓reduceIte]

end Mixed
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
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
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
