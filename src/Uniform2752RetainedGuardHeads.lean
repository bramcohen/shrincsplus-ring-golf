import Uniform2752InteriorBandDirectPrice
import Uniform2752RetainedContact

/-! RetainedContact2752 §6. At ten the direct intervals have a common
lift whenever they meet the same residue. Only the outer two intervals
can have private cells. At nine only far endpoints survive. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Guard
open Finset Contacts.Sieve.Large Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

variable {S : Finset Arc} {y : ℤ}

theorem bounds : ∀ x ∈ donors,
    -256 ≤ left 10 x ∧ right 10 x ≤ 768 ∧
    4*(lo x : ℤ) = max 0 (left 10 x) ∧
    4*(hi x : ℤ) = min 512 (right 10 x) ∧
    left 10 x < 512 ∧ 0 < right 10 x ∧
    (¬ far x → 0 ≤ left 9 x ∧ right 9 x ≤ 384) := by
  decide +kernel

theorem overlap (sub : S ⊆ donors) (hit : ∀ x ∈ S, Hit 10 y x)
    {a b : Arc} (ha : a ∈ S) (hb : b ∈ S) : lo b < hi a := by
  obtain ⟨_,z,l,r,e⟩ := hit a ha
  obtain ⟨_,w,l',r',e'⟩ := hit b hb
  obtain ⟨al,ar,_,ah,_,ap,_⟩ := bounds a (sub ha)
  obtain ⟨bl,br,bh,_,bp,_,_⟩ := bounds b (sub hb)
  unfold Geometry.same at e e'
  have : z = w := by omega
  omega

theorem extremes (h : Minimal S) (sub : S ⊆ donors) (hit : ∀ x ∈ S, Hit 10 y x)
    (ne : S.Nonempty) :
    (∃ a, S = {a}) ∨ (∃ a b, S = {a,b} ∧ lo a < lo b ∧ lo b < hi a ∧ hi a < hi b) := by
  obtain ⟨a,ha,low⟩ := S.exists_min_image lo ne
  obtain ⟨b,hb,high⟩ := S.exists_max_image lo ne
  have eq : S = {a,b} := by
    ext c
    simp only [mem_insert,mem_singleton]
    constructor
    · intro hc
      by_contra! bad
      have sep := h.skip ha hc hb (h.strict ha hc bad.1.symm (low c hc)).1
        (h.strict hc hb bad.2 (high c hc)).1
      exact sep.asymm (overlap sub hit ha hb)
    · rintro (rfl|rfl) <;> assumption
  by_cases ab : a = b
  · exact Or.inl ⟨b,by simpa [ab] using eq⟩
  have p := h.strict ha hb ab (low b hb)
  exact Or.inr ⟨a,b,eq,p.1,overlap sub hit ha hb,p.2⟩

def num (t : Bool) (n : ℕ) (x : Arc) := raw n x * (if t then 1 else Direct.base x)
def den (t : Bool) (x : Arc) := if t then 1 else divisor x
def rate (t : Bool) (n : ℕ) (x : Arc) : ℚ := if t then raw n x else Direct.price n x
def cap (t : Bool) : ℕ := if t then 10 else 22

theorem den_pos (t : Bool) (x : Arc) : (0 : ℚ) < den t x := by
  cases t
  · exact_mod_cast (show 0 < den false x from (positive x).1.trans_le (positive x).2)
  · simp [den]

theorem rate_eq (t : Bool) (n : ℕ) (x : Arc) :
    rate t n x = (num t n x : ℚ) / den t x := by
  cases t <;> simp [rate,num,den,Direct.price,surcharge,div_div_eq_mul_div]

theorem single : ∀ t : Bool, ∀ x ∈ donors, (t = true → x.1.val ≤ 1) →
    num t 10 x ≤ cap t * den t x ∧
    (far x → num t 9 x * 15 ≤ (if t then 225 else 403) * den t x) := by
  decide +kernel

theorem pair : ∀ t : Bool, ∀ a ∈ donors, ∀ b ∈ donors,
    (t = true → a.1.val ≤ 1) → (t = true → b.1.val ≤ 1) →
    lo a < lo b → lo b < hi a → hi a < hi b →
    num t 10 a * den t b + den t a * num t 10 b ≤ cap t * (den t a * den t b) := by
  decide +kernel

theorem ten (t : Bool) (h : Minimal S) (sub : S ⊆ donors)
    (hit : ∀ x ∈ S, Hit 10 y x) (ages : ∀ x ∈ S, t = true → x.1.val ≤ 1) :
    ∑ x ∈ S, rate t 10 x ≤ (cap t : ℚ) := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · simp
  rcases extremes h sub hit ne with ⟨a,rfl⟩ | ⟨a,b,rfl,l,m,r⟩
  · rw [sum_singleton,rate_eq,div_le_iff₀ (den_pos t a)]
    exact_mod_cast (single t a (sub (by simp)) (ages a (by simp))).1
  · have ab : a ≠ b := by rintro rfl; omega
    rw [sum_pair ab,rate_eq,rate_eq,div_add_div _ _ (den_pos t a).ne' (den_pos t b).ne',
      div_le_iff₀ (mul_pos (den_pos t a) (den_pos t b))]
    exact_mod_cast pair t a (sub (by simp)) b (sub (by simp))
      (ages a (by simp)) (ages b (by simp)) l m r

def shifted (y : ℤ) : Prop :=
  ∃ w d : ℤ, 256 ≤ w ∧ w ≤ 511 ∧
    (d = 512 ∨ d = -512 ∨ d = 513 ∨ d = -513 ∨ d = 1024 ∨ d = -1024) ∧ Geometry.same (w+d) y

theorem excluded (hy : shifted y) {z : ℤ} (l : 0 ≤ z) (r : z < 384) : ¬ Geometry.same z y := by
  obtain ⟨w,d,wl,wr,off,e⟩ := hy
  unfold Geometry.same at *
  rcases off with h|h|h|h|h|h <;> omega

theorem nine (t : Bool) (h : Minimal S) (sub : S ⊆ donors) (hy : shifted y)
    (hit : ∀ x ∈ S, Hit 9 y x) (ages : ∀ x ∈ S, t = true → x.1.val ≤ 1) :
    ∑ x ∈ S, rate t 9 x ≤ (if t then 225 else 403 : ℚ) / 15 := by
  have all : ∀ x ∈ S, far x := by
    intro x hx
    by_contra bad
    obtain ⟨_,z,l,r,e⟩ := hit x hx
    obtain ⟨p,q⟩ := (bounds x (sub hx)).2.2.2.2.2.2 bad
    exact excluded hy (p.trans l) (r.trans_le q) e
  have one := far_one h sub
  rw [filter_true_of_mem all] at one
  rcases S.eq_empty_or_nonempty with rfl | ne
  · cases t <;> norm_num
  obtain ⟨x,eq⟩ := card_eq_one.mp (one.antisymm (card_pos.mpr ne))
  have hx : x ∈ S := eq.symm ▸ mem_singleton_self _
  have p := (single t x (sub hx) (ages x hx)).2 (all x hx)
  rw [eq,sum_singleton,rate_eq,div_le_div_iff₀ (den_pos t x) (by norm_num)]
  cases t <;> simp only [Bool.false_eq_true, ↓reduceIte] at p ⊢ <;> exact_mod_cast p

theorem ratio {i : ℕ} (hi : 3 ≤ i) :
    ((2 : ℚ)^(i+2)-1) / (2^(i+1)-1) ≤ 31/15 := by
  have h : (16 : ℚ) ≤ 2^(i+1) := by
    calc
      _ = (2 : ℚ)^4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [div_le_div_iff₀ (by linarith) (by norm_num),pow_succ _ (i+1)]
  linarith


theorem interior_nine {i : ℕ} {x : ℤ} (lo : 0 < x) (hi : x < Geometry.size i)
    (age : i ≤ 8) (hy : shifted y) : ¬ Geometry.reaches (1024+x) (8-i) y := by
  intro hit
  by_cases h : i = 8
  · subst i
    change x < 256 at hi
    obtain ⟨w,l,r,e⟩ := hit
    obtain ⟨a,d,al,ar,off,f⟩ := hy
    change w < 1 at r
    change Geometry.same (1*(1024+x)+w) y at e
    unfold Geometry.same at e f
    rcases off with p|p|p|p|p|p <;> omega
  rw [show 8-i = (7-i)+1 by omega] at hit
  obtain ⟨z,e,_,_,a,b⟩ := Geometry.enclosure hit lo.le hi.le
    (Geometry.size_pos i) (Geometry.splitSize i (7-i))
  rw [show i+(7-i+1) = 8 by omega] at b
  have l := a lo
  have r : z < 256 := b hi
  exact excluded hy l (by omega) e

theorem interior_ten {i : ℕ} (low : 3 ≤ i) (age : i ≤ 8)
    {N : ℕ} (A : Finset (Fin N))
    (hit : ∀ j ∈ A, 0 < (j.val : ℤ) ∧ (j.val : ℤ) < Geometry.size i ∧
      Geometry.reaches (1024+j.val) (9-i) y) :
    ∑ _ ∈ A, ((2 : ℚ)^(i+2)-1) ≤ (2^(i+1)-1)*(31/15) := by
  rw [show 9-i = (8-i)+1 by omega] at hit
  have c : A.card ≤ 1 := by
    refine card_le_one.mpr fun j hj k hk => ?_
    let d := 8-i
    have p := Geometry.size_pos d
    have bound : 2 * Geometry.size d * Geometry.size i = 512 := by
      rw [← Geometry.splitSize,show i+(d+1) = 9 by dsimp [d]; omega]
      rfl
    have lift (l : Fin N) (hl : l ∈ A) : ∃ z : ℤ, 0 ≤ z ∧ z < 512 ∧
        2*Geometry.size d*l.val-Geometry.size d ≤ z ∧
        z < 2*Geometry.size d*l.val+Geometry.size d ∧ Geometry.same z y := by
      obtain ⟨a,b,r⟩ := hit l hl
      obtain ⟨z,u,v,e⟩ := Geometry.lift r
      change 2*Geometry.size d*l.val-Geometry.size d ≤ z at u
      change z < 2*Geometry.size d*l.val+Geometry.size d at v
      have nn : 0 ≤ 2 * Geometry.size d := by omega
      have l1 := mul_le_mul_of_nonneg_left (show 1 ≤ (l.val : ℤ) by omega) nn
      have l2 := mul_le_mul_of_nonneg_left
        (show (l.val : ℤ)+1 ≤ Geometry.size i by omega) nn
      rw [mul_add,mul_one] at l2
      rw [mul_one] at l1
      exact ⟨z,by omega,by omega,u,v,e⟩
    obtain ⟨z,a,b,u,v,e⟩ := lift j hj
    obtain ⟨w,f,g,r,s,o⟩ := lift k hk
    unfold Geometry.same at e o
    have zw : z = w := by omega
    have sep (x x' : ℤ) (h : x < x') :
        2*Geometry.size d*x+Geometry.size d ≤ 2*Geometry.size d*x'-Geometry.size d := by
      have l := mul_le_mul_of_nonneg_left (show x+1 ≤ x' by omega)
        (show 0 ≤ 2 * Geometry.size d by omega)
      rw [mul_add,mul_one] at l
      omega
    apply Fin.ext
    rcases lt_trichotomy (j.val : ℤ) k.val with lt|eq|gt
    · have := sep _ _ lt
      omega
    · omega
    · have := sep _ _ gt
      omega
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_of_le_one_left (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    (show (A.card : ℚ) ≤ 1 by exact_mod_cast c)).trans ?_
  rw [mul_comm]
  exact (div_le_iff₀ (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))).mp (ratio low)

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Guard
