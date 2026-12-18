import Alias29ContactsPairProgress
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10800
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status}
  {u b : ℕ} {f : Fin 4 → Bool} {m : Mask}

def raw (g : Status) (o : Option Bool) (v : Bool) (r : Choice) : ℚ :=
  if o=band g r then if v ∧ r.radius=2 then 0 else basePrice r false else 0

def rawProd (g : H → Status) (p : Pick H) (r : H → Choice) (v : Bool) :=
  ∏ j, raw (g j) (p j) v (r j)

theorem rawNormal (r : H → Choice) (p : Pick H) :
    rawProd g p r false = if p=pickBand g r then ∏ j, basePrice (r j) false else 0 := by
  split
  · rename_i h;subst p;simp [rawProd,raw,pickBand]
  rename_i h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  apply prod_eq_zero (mem_univ j)
  exact if_neg hj

theorem rawThin (r : H → Choice) (p : Pick H) :
    rawProd g p r true = if has r 2 then 0 else rawProd g p r false := by
  split
  · rename_i h
    obtain ⟨j,hj⟩ := h
    apply prod_eq_zero (mem_univ j)
    simp [raw,hj]
  rename_i h
  apply prod_congr rfl
  intro j _
  have v : (r j).radius ≠ 2 := fun e => h ⟨j,e⟩
  simp [raw,v]

theorem rawBlend {a : Labeling m H} (x : Choices g u b f (role a)) (F : ℕ → ℚ) (p : Pick H) :
    (if p=pickBand g (picked x) then
      (∏ j, basePrice (picked x j) (defer (picked x) j)) * F (tagOf m (picked x)) else 0) =
      blend m (rawProd g p (picked x) false) (rawProd g p (picked x) true) F := by
  have t := productCoupon (picked x) (fun _ => .centered) u b (onlyFour x)
  simp only [chooseBand,band,Status.live,true_or,↓reduceIte,sideRate,one_mul] at t
  rw [rawThin,rawNormal,blend,tagOf,←t]
  simp only [couponFactor,actualFour,Nat.cast_ofNat]
  split_ifs <;> ring

def sumRaw (g : H → Status) (u b : ℕ) (f : Fin 4 → Bool) (m : Mask) (p : Pick H)
    (v : Bool) (F : (H → Choice) → (H → Fin (radix b)) → ℚ) :=
  ∑ a : Labeling m H, ∑ i : Choices g u b f (role a), ∑ z,
    rawProd g p (picked i) v * F (picked i) z

def resolve (m : Mask) (k : Bool → ℕ → ℚ) :=
  if m.Nonempty then (k false 2+k true 2)/8 else k true 0 + (k false 1-k true 1)/2

theorem peel (g : H → Status) (u b : ℕ) (f : Fin 4 → Bool) (m : Mask) (p : Pick H)
    (F : ℕ → (H → Choice) → (H → Fin (radix b)) → ℚ) :
    base g u b f m (fun r z => F (tagOf m r) r z) p =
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
    rw [rawBlend i (fun n => F n (picked i) z),blend]
    simp only [h,↓reduceIte]
    ring
#print axioms peel
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
