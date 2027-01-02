import Uniform2754OutsideTripleWindowBill
import Uniform2754OutsideTripleInteriorSlot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Prefix
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 23000
section
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
def fixed (k : Fin 3) (m : ℕ) (x y : Ticket) :=
  (draw k x).1.1 = (draw k y).1.1 ∧ (draw k x).2 = (draw k y).2 ∧
  (∀ i : Fin 44, m ≤ i.val → (draw k x).1.2 i = (draw k y).1.2 i) ∧
  (Event.path k x).site m = (Event.path k y).site m

variable {k : Fin 3} {m : ℕ} {x y z : Ticket}

theorem later (h : fixed k m x y) (u : ℕ) (hu : m ≤ u) (u44 : u ≤ 44) :
    (Event.path k x).site u = (Event.path k y).site u := by
  induction u, hu using Nat.le_induction with
  | base => exact h.2.2.2
  | succ u hu ih =>
    have b : (Event.path k x).dir u = (Event.path k y).dir u :=
      h.2.2.1 ⟨u,by omega⟩ hu
    rw [Path.follows,Path.follows,ih (by omega),b]

theorem midUnique (h : fixed k m x z) (g : fixed k m y z) (hm : m ≤ 22)
    (mid : (Event.path k x).site 11 = (Event.path k y).site 11) : x=y := by
  have aux {x z : Ticket} (p : fixed k m x z) : same k 0 x z :=
    ⟨⟨p.1,p.2.1,fun i hi => p.2.2.1 i (by omega)⟩,later p 22 hm (by decide)⟩
  exact unique (aux h) (aux g) (by decide) mid

private def code (w : Bits m) : Fin (2^m) := ⟨encode m w,small _ _⟩
private theorem surj : Surjective (code (m:=m)) :=
  ((Fintype.bijective_iff_injective_and_card (code (m:=m))).mpr
    ⟨fun _ _ e => faithful m (congrArg Fin.val e),by rw [bitCount,Fintype.card_fin]⟩).2

def replace (k : Fin 3) (m : ℕ) (x : Ticket) (w : Bits m) :=
  (draw k).symm (((draw k x).1.1,fun i =>
    if h : i.val < m then w ⟨i.val,by omega⟩
    else (draw k x).1.2 i),(draw k x).2)

theorem still (k : Fin 3) (m : ℕ) (x : Ticket) (w : Bits m) :
    (draw k x).1.1 = (draw k (replace k m x w)).1.1 ∧ (draw k x).2 = (draw k (replace k m x w)).2 ∧
    (∀ i : Fin 44, m ≤ i.val → (draw k x).1.2 i = (draw k (replace k m x w)).1.2 i) := by
  unfold replace
  rw [Equiv.apply_symm_apply]
  refine ⟨rfl,rfl,?_⟩
  intro i h
  dsimp only
  rw [dif_neg (show ¬ (i.val < m) by omega)]

theorem reads (k : Fin 3) {m : ℕ} (hs : m ≤ 44) (x : Ticket) (w : Bits m) :
    read (Event.path k (replace k m x w)) 0 m = w := by
  funext i
  let l : Fin 44 := ⟨i.val,by omega⟩
  simp only [read,zero_add]
  change (draw k (replace k m x w)).1.2 l = w i
  unfold replace
  rw [Equiv.apply_symm_apply]
  dsimp only
  rw [dif_pos (show l.val < m by dsimp [l]; omega)]

private theorem imageBound {A : Type} [Fintype A] (S : Finset ℕ) (P : A → Prop)
    (f : ℕ → A) (loc : ∀ a ∈ S,P (f a))
    (inj : ∀ a ∈ S,∀ b ∈ S,f a=f b → a=b) : S.card ≤ (univ.filter P).card :=
  card_le_card_of_injOn f (fun a h => mem_filter.mpr ⟨mem_univ _,loc a h⟩) inj

theorem count (k : Fin 3) {m : ℕ} (hs : m ≤ 44) (x : Ticket) :
    (2^m / 2049) ≤ (univ.filter (fixed k m x)).card := by
  let p := Event.path k x
  let base := (p.site 0).val * 2^m
  let z := p.site (m)
  let S := band base (2^m) z.val
  have get : ∀ a ∈ S, ∃ w : Bits m, base + encode m w = a := by
    intro a h
    obtain ⟨l,u⟩ := mem_Ico.mp (mem_filter.mp h).1
    obtain ⟨w,e⟩ := surj (m:=m) ⟨a-base,by omega⟩
    have d : encode m w = a-base := congrArg Fin.val e
    exact ⟨w,by omega⟩
  choose! word hw using get
  refine le_trans (show (2^m / 2049) ≤ S.card from bandMin base (2^m) z.val z.isLt) ?_
  refine imageBound S (fixed k m x) (fun a => replace k m x (word a)) ?_ ?_
  · intro a ha
    have h := still k m x (word a)
    refine ⟨h.1,h.2.1,h.2.2,?_⟩
    apply Fin.ext
    have st : (Event.path k (replace k m x (word a))).site 0 = p.site 0 :=
      by have d := congrArg Fin.val h.1.symm; exact Fin.ext d
    have r := position (Event.path k (replace k m x (word a))) 0 m
    rw [zero_add,st,reads k hs] at r
    rw [r]
    change z.val = (base+encode m (word a))%2049
    rw [hw a ha]
    exact (mem_filter.mp ha).2.symm
  · intro a ha b hb e
    have u := congrArg (fun y => read (Event.path k y) 0 m) e
    rw [reads k hs,reads k hs] at u
    exact (hw a ha).symm.trans ((congrArg (fun v => base+encode m v) u).trans (hw b hb))

#print axioms count
end

open Finset Contacts Batch Function Tensor Paths Repair
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n : ℕ} {k : Fin 3} {j m : ℕ} {r : Ticket} {W : Bucket n → ℚ}

private theorem injectStep {x y : Site} {b : Bool} (e : Alias29.step x b = Alias29.step y b) : x=y := by
  have h := Geometry.childInjective (eqChild _ _ _ _ e)
  apply Fin.ext
  unfold Geometry.same at h
  omega

private theorem slotUnique {c b : Bool} {u v : Site}
    (x : slotSite k r c b u) (y : slotSite k r c b v) : u=v := by
  cases c
  · exact injectStep ((show _ = Alias29.step u b from x).symm.trans y)
  change ∃ p, Alias29.step p (!b) = Sibling (Event.path k r) 10 ∧ u = Alias29.step p b at x
  change ∃ p, Alias29.step p (!b) = Sibling (Event.path k r) 10 ∧ v = Alias29.step p b at y
  obtain ⟨p,h,rfl⟩ := x
  obtain ⟨q,g,rfl⟩ := y
  rw [injectStep (h.trans g.symm)]

def cost (m : ℕ) : ℚ := 1 / ((2^m / 2049 : ℕ):ℚ)

set_option linter.constructorNameAsVariable false in
theorem single (i : Fin n) (c b : Bool) (hm : 15 ≤ m) (hi : m ≤ 22)
    (nn : ∀ a, 0 ≤ W a) (stable : ∀ a x y, fixed k m x y → W (update a i x) = W (update a i y)) :
    (∑ a, if slotSite k r c b ((Event.path k (a i)).site 11) then W a else 0)
      ≤ cost m * ∑ a,W a := by
  have pos : (0:ℚ) < ((2^m / 2049 : ℕ):ℚ) := by
    exact_mod_cast (show (0:ℕ) < 2^m/2049 by interval_cases m <;> decide)
  unfold cost
  apply pivot_bound _ _ i
  intro a
  simp only [update_self]
  refine disjointCharge _ (fixed k m) (fun x => W (update a i x))
    _ (fun x => nn _) (by positivity) ?_ ?_
  · intro x y w tx ty hx hy
    exact midUnique hx hy hi (slotUnique tx ty)
  intro x _
  rw [←sum_filter]
  have e : (∑ y ∈ univ.filter (fixed k m x), W (update a i y)) =
      ∑ _y ∈ univ.filter (fixed k m x), W (update a i x) := by
    apply sum_congr rfl
    intro y hy
    rw [mem_filter] at hy
    exact (stable a x y hy.2).symm
  rw [e,sum_const,nsmul_eq_mul,one_div,←div_eq_inv_mul,le_div_iff₀ pos,mul_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Prefix.count k (by omega : m ≤ 44) x)) (nn _)

def named (v : Names n) := univ.image v.2

theorem invariant (hj : j ≤ 27) (hm : m ≤ 22) (v : Names n) (a : Bucket n)
    (i : Fin n) (ok : i ∈ named v → m ≤ j+1) (x y : Ticket) (h : fixed k m x y) :
    booked k j r v (update a i x) = booked k j r v (update a i y) := by
  have d : tag k ∘ update a i x = tag k ∘ update a i y := by
    funext b
    by_cases eq : b=i
    · subst b
      simp only [comp_apply,update_self]
      exact Prod.ext (later h 44 (by omega) le_rfl) (congrArg (fun z => z.2.1) h.2.1)
    simp only [comp_apply,update_of_ne eq]
  unfold booked
  rw [d]
  apply congrArg Masks.ind
  apply propext
  refine and_congr (forall_congr' (fun b => ?_)) Iff.rfl
  by_cases eq : b=i
  · subst b
    simp only [update_self]
    by_cases p : i ∈ named v
    · have lim := ok p
      have u (z : ℕ) (hz : z ≤ 1) :
          (solo k x).pos () (j+1+z) = (solo k y).pos () (j+1+z) :=
        later h (j+1+z) (by omega) (by omega)
      simp only [assigned,FrameOf.marker,u 1 le_rfl,
        u (far v.1) (by unfold far; split <;> omega),
        u (Triple.near v.1) (by unfold Triple.near; split <;> omega)]
    have ne (l) : i ≠ v.2 l := by rintro rfl;exact p (mem_image_of_mem _ (mem_univ _))
    simp [assigned,ne]
  simp only [update_of_ne eq]

#print axioms single
#print axioms invariant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Prefix
