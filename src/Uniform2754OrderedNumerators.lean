import Uniform2754OrderedViews

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

def count {α : Type} [Fintype α] (P : α → Prop) : ℕ :=
  (univ.filter P).card

theorem probability_count {α : Type} [Fintype α] (P : α → Prop) :
    probability P = (count P : ℚ) / Fintype.card α := by
  unfold probability avg count
  congr 1
  simp only [Masks.ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

def units (k : Fin 3) (x : Ticket) (i n : ℕ) (g : List Cover.Tile) : ℕ :=
  if h : g.length ≤ n then n.descFactorial g.length *
    count (fixedRole k x i g (Fin.castLEEmb h)) else 0

def denominator (n : ℕ) := Fintype.card (Bucket n)

theorem quote_units (k : Fin 3) (x : Ticket) (i n : ℕ) (hi : i < 44) (g : List Cover.Tile) :
    roleQuote k x i n hi g = (units k x i n g : ℚ) / denominator n := by
  unfold roleQuote units
  by_cases h : g.length ≤ n
  · rw [dif_pos h,dif_pos h,← (roleRule k x i g hi (Fin.castLEEmb h)).pass.total,
      probability_count,Nat.cast_mul,mul_div_assoc]
    rfl
  rw [dif_neg h,dif_neg h,Nat.cast_zero,zero_div]

def numerator (k : Fin 3) (j mv e : ℕ) (x : Ticket) :=
  ∑ g ∈ templates (min 11 (45-j)) (mv+3), units k x j (e+1) g

theorem charge_eq (k : Fin 3) (j : ℕ) (m : Fin 9) (e : ℕ) (hi : j < 44) (x : Ticket) :
    charge k e j m hi x = (numerator k j m.val e x : ℚ) / denominator (e+1) := by
  rw [numerator,Nat.cast_sum,sum_div]
  exact sum_congr rfl fun g _ => quote_units k x j (e+1) hi g

def listOf (s : Finset Ticket) (k : Fin 3) (j mv e : ℕ) : Finset ℕ :=
  s.image (numerator k j mv e)

theorem member (k : Fin 3) {s : Finset Ticket} (h : Covers k s) (j : ℕ) (m : Fin 9) (e : ℕ) (hi : j < 44) (x : Ticket) :
    ∃ c ∈ listOf s k j m.val e, charge k e j m hi x = (c : ℚ) / denominator (e+1) := by
  obtain ⟨y,hy,eq⟩ := h x
  unfold listOf
  refine ⟨numerator k j m.val e y,mem_image_of_mem _ hy,?_⟩
  rw [← charge_eq k j m e hi y]
  exact sum_congr rfl fun g _ => quote_eq eq hi g _

def ceiling (s : Finset Ticket) (k : Fin 3) (j mv e : ℕ) : ℚ :=
  ((listOf s k j mv e).sup id : ℕ) / (denominator (e+1) : ℚ)

theorem uniform (k : Fin 3) {s : Finset Ticket} (h : Covers k s) (j : ℕ) (m : Fin 9) (e : ℕ) (hi : j < 44) (x : Ticket) :
    charge k e j m hi x ≤ ceiling s k j m.val e := by
  obtain ⟨c,mem,eq⟩ := member k h j m e hi x
  rw [eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_sup (f:=id) mem)) (Nat.cast_nonneg _)

theorem attained (k : Fin 3) {s : Finset Ticket} (cover : Covers k s) (j : ℕ) (m : Fin 9) (e : ℕ) (hi : j < 44) :
    ∃ x : Ticket, ceiling s k j m.val e = charge k e j m hi x := by
  obtain ⟨y,_,maximal⟩ := cover.witness e m hi
  refine ⟨y,le_antisymm ?_ (uniform k cover j m e hi y)⟩
  rw [charge_eq]
  unfold ceiling
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Finset.sup_le
  intro z hz
  unfold listOf at hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  have h := maximal x
  rw [charge_eq,charge_eq] at h
  have pos : 0 < (denominator (e+1) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right pos).mp h)

#print axioms uniform
#print axioms attained
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
