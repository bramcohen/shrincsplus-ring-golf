import Alias29ContactsPairProgress
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10800
section
open Contacts Paths Finset
open scoped Classical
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

open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
variable {H : Type} [Fintype H]
def polarity (d : Mask) (i : Fin 4) (x : Bool) : ℚ :=
  if i ∈ d then if x then 1 else 0 else if x then -1 else 1
def orientation (d : Mask) (x : Masks.Mask) := ∏ i, polarity d i (x i)
def testRank (b : ℕ) (a : Fin (radix b)) (x : Masks.Mask) : Quad :=
  fun i => if x i then vec b a i else cap b+1

theorem signOne (d : Mask) (i : Fin 4) (P : H → Prop) :
    Masks.ind ((∃ j,P j) ↔ i∉d) =
      ∑ v : Bool, polarity d i v * ∏ j, Masks.ind (v=true → ¬P j) := by
  simp only [←Masks.allProduct]
  simp only [Fintype.sum_bool,polarity,Masks.ind]
  by_cases e : ∃ j,P j
  · have h := not_forall_not.mpr e
    by_cases k : i ∈ d <;> simp [k,e,h]
  have h := not_exists.mp e
  by_cases k : i ∈ d <;> simp [k,e,h]

theorem testOne (b : ℕ) (a z : Fin (radix b)) (r : Choice) (x : Masks.Mask) :
    (∏ i, Masks.ind (x i=true → ¬vec b a i < offerAt b (r.run.atom 1) z i)) =
      Masks.ind (offerAt b (r.run.atom 1) z ≤ testRank b a x) := by
  rw [←Masks.allProduct]
  apply congrArg Masks.ind
  apply propext
  apply forall_congr'
  intro i
  have u := offerBound b (r.run.atom 1) z i
  cases h : x i <;> simp [testRank,h,u]

theorem signedMask (b : ℕ) (d : Mask) (r : H → Choice) (z : H → Fin (radix b)) (a : Fin (radix b)) :
    Masks.ind (matchesMask b d r z a) =
      ∑ x : Masks.Mask, orientation d x *
        ∏ j, Masks.ind (offerAt b ((r j).run.atom 1) (z j) ≤ testRank b a x) := by
  rw [matchesMask,Masks.allProduct]
  simp only [hitDigit,signOne]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib,prod_comm (s:=univ) (t:=univ)]
  simp only [testOne,orientation]
#print axioms signedMask
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
