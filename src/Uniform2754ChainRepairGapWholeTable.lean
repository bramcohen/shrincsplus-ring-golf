import Uniform2754ChainRepairGapWholeRaw
import Uniform2754ChainRepairGapDetailedWindow
import Alias29ContactsPairKron
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ}
section
variable {g : H → Status} {r : H → Choice} {w : Window} {m : Mask}

def trim (w : Window) : Window := { w with x:=min 4 w.x,y:=min 4 w.y,z:=min 4 w.z }

theorem Describes.small (d : Describes b g w) : Fits b g (trim w) := by
  have t (a i) (h : badgeFits a i) : within (min 4 a) i := by
    unfold badgeFits at h
    unfold within
    omega
  refine ⟨d.reach.1,d.k,?_,?_,?_,d.tx,d.ty,d.tz,t _ _ d.capX,t _ _ d.capY,t _ _ d.capZ,?_⟩
  · rw [d.x];rfl
  · rw [d.y];rfl
  · exact min_le_min le_rfl d.z
  have := d.size
  simp only [trim];omega

theorem deferral (g : H → Status) (m : Mask) {f : Bits 4} {l : Labeling m H}
    (x : Choices g u b f (role l)) :
    (∏ j,basePrice (picked x j) false) =
      (∏ j,basePrice (picked x j) (mark4 (picked x) j)) * discount m := by
  have d (a : H → Choice) (j : H) :
      basePrice (a j) false = basePrice (a j) (mark4 a j) * (if four a j then 4 else 1) := by
    by_cases e : four a j
    · have h := e.1
      have dd : (a j).shape≠.dark := by
        generalize a j=q at h ⊢
        cases q with
        | plain r => exact (plainSmall r h).elim
        | muted i o b => simp [Choice.shape]
      simp [basePrice,mark4,e,dd,prepaid,h]
    simp [mark4,e]
  simp_rw [d (picked x)]
  rw [prod_mul_distrib]
  refine congrArg (_ * ·) ?_
  rw [←prod_filter]
  unfold discount
  split
  · rename_i h
    obtain ⟨a,t⟩ := existsFour (picked x) ((actualFour x).mpr h)
    have eq : univ.filter (four (picked x))={a} := by
      ext j
      rw [mem_filter,mem_singleton]
      exact ⟨fun y => onlyFour x j a y.2 t,fun e => e.symm ▸ ⟨mem_univ _,t⟩⟩
    rw [eq,prod_singleton]
  rename_i h
  have eq : univ.filter (four (picked x))=∅ := eq_empty_iff_forall_notMem.mpr
    (fun j y => h ((actualFour x).mp ⟨j,(mem_filter.mp y).2.1⟩))
  rw [eq,prod_empty]
#print axioms deferral
end

variable {g : H → Status} {w : Window} {m : Mask} {p : Pick H} {f : Bits 4}

theorem wholeRead (d : Mask) (V : ℕ → ℚ) (h : Describes b g w)
    (v : weight g u b p ≠ 0) :
    wholeBase g u b f m (fun r z => avg (fun t => Masks.ind (matchesMask b d r z t)) *
      V (stays r)) p =
      readPrice (Fintype.card H) b (matrixPower u b (Fintype.card H) w.k (load p) m f false d) V /
        discount m := by
  have eq := sumEq v h.small m f false d V
  change sumRaw _ _ _ _ _ _ _ _ = readPrice _ _ (matrixPower _ _ _ w.k _ _ _ _ _) _ at eq
  rw [←eq]
  unfold wholeBase sumRaw
  simp only [sum_div]
  refine sum_congr rfl fun l _ => sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  have pos : discount m ≠ 0 := by unfold discount;split <;> norm_num
  rw [rawNormal,deferral]
  split
  · field_simp
  simp

def wholeRow (u b q : ℕ) (w : Window) (i j : Bool) (F : Scalar) (x : Bits 4) (n : Bool → ℕ) :=
  ∑ d : Mask,let m := needMask i d
    readPrice q b (matrixPower u b q w.k n m (stencil b x) false d)
      (fun s => F (pending d) (paid j d) (projectedWindow w q (w.k+n false+n true) s m)) /
      discount m / (radix b:ℚ)^q

theorem wholeStep (i j : Bool) (h : Describes b g w) {F : Scalar} {L : Local H}
    (next : ∀ i j g w, Describes (b+1) g w → L i j g ≤ F i j w) :
    avg (fun x => linear u b x mark4 L i j g) ≤
      ∑ p,weight g u b p * avg (fun x => wholeRow u b (Fintype.card H) w i j F x (load p)) := by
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
  exact congrArg (· / _) (wholeRead d (fun s => F (pending d) (paid j d)
    (projectedWindow w (Fintype.card H) (w.k+load p false+load p true) s (needMask i d))) h e)
#print axioms wholeStep
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
