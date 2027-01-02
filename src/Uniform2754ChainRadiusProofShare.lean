import Uniform2754ChainRadiusProofTag
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 11500
section
variable {H : Type} [Fintype H] [DecidableEq H]
  {b u : ℕ} {g : H → Status} {w : Window}
namespace Duty
def taggedOriented (g : H → Status) (u b : ℕ) (x : Bits 4) (F : Scalar) (w : Window)
    (i j : Bool) (p : Pick H) :=
  ∑ d : Mask, let m := needMask i d
    base g u b (stencil b x) m
      (fun r z => avg (fun t => Masks.ind (matchesMask b d r z t)) *
        F (pending d) (paid j d) (fullStep w (Fintype.card H)
          (w.k+load p false+load p true) (stays r) (Refined.tag m r))) p /
            (radix b:ℚ)^Fintype.card H

theorem taggedCompress (h : Tagged b g w) (x : Bits 4) (i j : Bool) (p : Pick H)
    (v : weight g u b p ≠ 0) {F : Scalar} {L : Local H}
    (next : ∀ i j g v t,
      let W := fullStep w (Fintype.card H) (w.k+load p false+load p true) v t
      Tagged (b+1) g W → L i j g ≤ F i j W) :
    panel g u b x L i j p ≤ taggedOriented g u b x F w i j p := by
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
    have t := h.step x l y v
    apply mul_le_mul_of_nonneg_left
    · exact mul_le_mul_of_nonneg_left (next _ _ _ _ _ t) (nonnegAvg _)
    apply prod_nonneg
    intro j _
    unfold basePrice;split <;> positivity
  exact le_rfl
#print axioms taggedCompress
end Duty
end

variable {H : Type} [Fintype H] [DecidableEq H]
  {b u : ℕ} {g : H → Status} {w : Window}
namespace Duty
variable {p : Pick H} {f : Fin 4 → Bool} {m : Mask}
namespace TaggedTransfer
theorem rawBlend {a : Labeling m H} (x : Choices g u b f (role a)) (F : ℕ → ℚ) (p : Pick H) :
    (if p=pickBand g (picked x) then
      (∏ j, basePrice (picked x j) (defer (picked x) j)) * F (Refined.tag m (picked x)) else 0) =
      Refined.splitPrice m (rawProd g p (picked x) false) (rawProd g p (picked x) true) F := by
  have t := productCoupon (picked x) (fun _ => .centered) u b (onlyFour x)
  simp only [chooseBand,band,Status.live,true_or,↓reduceIte,sideRate,one_mul] at t
  rw [rawThin,rawNormal,Refined.splitPrice,Refined.tag,←t]
  simp only [couponFactor,actualFour,Nat.cast_ofNat]
  split_ifs <;> ring

def resolve (m : Mask) (k : Bool → ℕ → ℚ) :=
  if m.Nonempty then k true 3/4 + (k false 2-k true 2)/8 else k true 0 + (k false 1-k true 1)/2

theorem peel (g : H → Status) (u b : ℕ) (f : Fin 4 → Bool) (m : Mask) (p : Pick H)
    (F : ℕ → (H → Choice) → (H → Fin (radix b)) → ℚ) :
    base g u b f m (fun r z => F (Refined.tag m r) r z) p =
      resolve m (fun v h => sumRaw g u b f m p v (F h)) := by
  unfold base sumRaw resolve
  split <;> rename_i h <;> simp only [sum_div,←sum_add_distrib,←sum_sub_distrib]
  all_goals
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro z _
    rw [rawBlend i (fun n => F n (picked i) z),Refined.splitPrice]
    simp only [h,↓reduceIte]
    ring
theorem resolveDiv (m : Mask) (Y : Bool → ℕ → ℚ) (c : ℚ) :
    resolve m Y / c = resolve m (fun v a => Y v a / c) := by
  unfold resolve;split <;> ring

theorem resolveAvg (m : Mask) (Y : Bits 4 → Bool → ℕ → ℚ) :
    avg (fun x => resolve m (Y x)) = resolve m (fun v a => avg (fun x => Y x v a)) := by
  unfold avg resolve
  split_ifs <;> simp only [←sum_div,sum_add_distrib,sum_sub_distrib] <;> ring


def sharedTag (u b q : ℕ) (w : Window) (i j : Bool) (n : Bool → ℕ) (F : Scalar) :=
  ∑ d : Mask, let m := needMask i d
    resolve m (fun v a => ticketPrice u b w.k n m v d (fun s =>
      F (pending d) (paid j d) (fullStep w q (populationSize w.k n) s a)))

theorem sharedEq (h : weight g u b p ≠ 0) (r : Tagged b g w)
    (l : populationSize w.k (load p) ≤ Fintype.card H) (i j : Bool) (F : Scalar) :
    avg (fun x => taggedOriented g u b x F w i j p) =
      sharedTag u b (Fintype.card H) w i j (load p) F := by
  unfold taggedOriented sharedTag
  rw [avgSeries]
  apply sum_congr rfl
  intro d _
  let m := needMask i d
  let V (a s : ℕ) := F (pending d) (paid j d)
    (fullStep w (Fintype.card H) (populationSize w.k (load p)) s a)
  let Y (x : Bits 4) (v : Bool) (a : ℕ) := normalizedPrice m (stencil b x) v d (V a) g u b p
  refine Eq.trans (b:=avg fun x => resolve m (Y x)) ?_ ?_
  · apply congrArg avg
    funext x
    exact (congrArg (· / (radix b:ℚ)^Fintype.card H) (peel g u b (stencil b x) m p
      (fun a y z => avg (fun t => Masks.ind (matchesMask b d y z t)) * V a (stays y)))).trans
      (resolveDiv _ _ _)
  rw [resolveAvg]
  apply congrArg (resolve m)
  funext v a
  simp_rw [Y,shortPrice _ _ _ _ _ h (clipped r.fit.toFullFits) l]
  exact ticketEq u b w.k (load p) m v d (V a)

#print axioms sharedEq
end TaggedTransfer
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
