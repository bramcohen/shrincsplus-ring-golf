import TrioFibres
namespace Short2755.Primary.Trio.Joint
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

structure Mark where
  gap : ℕ
  parent : Fin 2049
  bit : Fin 2
def Mark.L (t : Mark) := 2^t.gap
def Mark.after (t : Mark) := (2*t.parent.val+t.bit.val)%2049
def Mark.cap (t : Mark) := (t.L+2048)/2049
def Mark.firstCap (t : Mark) := (16*t.L+2048)/2049 - t.L/2049
def Mark.rate (t : Mark) : ℚ := t.cap/(2*(t.L:ℚ))
def Mark.firstRate (t : Mark) : ℚ := t.firstCap/(15*2*(t.L:ℚ))

-- A mark specifies the parent and bit at one fixed edge. Its gap
-- counts unrestricted intervening bits since the preceding mark.
def size (tail : ℕ) : List Mark → ℕ
  | [] => tail
  | t::l => (2*t.L) * size tail l

def blocks (bit suffix : ℕ) (heads tails : Finset ℕ) : Finset ℕ :=
  (heads ×ˢ tails).image fun p => (2*p.1+bit)*suffix+p.2

def runs (tail : ℕ) (start : ℕ) : List Mark → Finset ℕ
  | [] => range tail
  | t::l => blocks t.bit (size tail l) (fibre (start*t.L) t.L t.parent)
      (runs tail t.after l)

def firstRuns (tail : ℕ) (origin : Fin 16) (t : Mark) (l : List Mark) :=
  blocks t.bit (size tail l) (initial origin t.L t.parent) (runs tail t.after l)

theorem blocksCap (b s : ℕ) (f g : Finset ℕ) :
    (blocks b s f g).card ≤ f.card*g.card :=
  card_image_le.trans_eq (card_product _ _)

theorem enterRuns (tail start : ℕ) (t : Mark) (l : List Mark) {v z : ℕ}
    (hv : v < t.L) (hp : (start*t.L+v)%2049 = t.parent)
    (hz : z ∈ runs tail t.after l) :
    (2*v+t.bit.val)*size tail l+z ∈ runs tail start (t::l) := by
  rw [runs]
  exact mem_image.mpr ⟨(v,z),mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr hv,hp⟩, hz⟩,rfl⟩

theorem enterFirst (tail : ℕ) (origin : Fin 16) (t : Mark) (l : List Mark) {v z : ℕ}
    (hv : v < 16*t.L) (diff : v < origin.val*t.L ∨ (origin.val+1)*t.L ≤ v)
    (hp : v%2049 = t.parent) (hz : z ∈ runs tail t.after l) :
    (2*v+t.bit.val)*size tail l+z ∈ firstRuns tail origin t l := by
  exact mem_image.mpr ⟨(v,z),mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hv,by simpa using hp⟩,diff⟩,hz⟩,rfl⟩

def volume (l : List Mark) := (l.map Mark.rate).prod
theorem combo (t : Mark) (n : ℕ) :
    ((2*t.L*n:ℕ):ℚ) * t.rate = (t.cap:ℚ)*n := by
  have hl : (0:ℚ) < t.L := by unfold Mark.L; positivity
  unfold Mark.rate
  push_cast
  field_simp

theorem joint (tail start : ℕ) (l : List Mark) :
    ((runs tail start l).card:ℚ) ≤ (size tail l:ℚ)*volume l := by
  induction l generalizing start with
  | nil => simp [runs,size,volume]
  | cons t l ih =>
    rw [runs]
    have b := (blocksCap t.bit (size tail l) (fibre (start*t.L) t.L t.parent)
      (runs tail t.after l)).trans (Nat.mul_le_mul_right _ (upper _ _ _))
    apply (Nat.cast_le.mpr b).trans
    rw [Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_left (ih t.after) (by positivity)).trans
    unfold volume
    rw [size,List.map_cons,List.prod_cons,←mul_assoc,←mul_assoc,combo]
    exact le_rfl

theorem jointStart (tail : ℕ) (origin : Fin 16) (t : Mark) (l : List Mark) :
    ((firstRuns tail origin t l).card:ℚ) ≤
      (15*(size tail (t::l):ℚ)) * (t.firstRate * volume l) := by
  have b := (blocksCap t.bit (size tail l) (initial origin t.L t.parent)
    (runs tail t.after l)).trans
    (Nat.mul_le_mul_right _ (initialUpper origin.isLt t.parent.isLt _))
  apply (Nat.cast_le.mpr b).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left (joint tail t.after l) (by positivity)).trans
  change (t.firstCap:ℚ) * _ ≤ _
  have hl : (0:ℚ) < t.L := by unfold Mark.L; positivity
  rw [size,Mark.firstRate]
  push_cast
  exact le_of_eq (by field_simp)
#print axioms joint
#print axioms jointStart
end
end Short2755.Primary.Trio.Joint
