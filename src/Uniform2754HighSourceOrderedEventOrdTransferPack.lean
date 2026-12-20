import Uniform2754HighSourceOrderedEventOrdTransferTags
import Uniform2754HighSourceOrderedEventOrdTransferFork

/-! A child row with its visible pins still attached. Adding a hidden
copy increments its multiplicity. Adding a mark twice gives zero. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace RequestForest
open ForestJoint ForestMass PinFlow

def pinSet (t : ℕ) (s : Slice) : Finset Pin := s.image (Prod.mk t)

def hide (x : RequestRow) (c : Site) : RequestRow :=
  ⟨x.marks,fun y => (if y = c then 1 else 0) + x.hidden y⟩

def showMark (x : RequestRow) (c : Site) : RequestRow :=
  ⟨insert c x.marks,x.hidden⟩

variable (R : ℕ → Slice) (b : ℕ → ℚ) (P : Finset Pin) (E : ForestMass.Field)
local notation "L" => labels R b P E 46
local notation "F" => branch R P E L
local notation "C₀" => (PinFlow.C : ℝ →+* PinFlow Pin)

def packed (t : ℕ) (x : RequestRow) : PinFlow Pin :=
  tags (pinSet t x.marks) * requests R b P E t x

private theorem add_copy {M : Type} [CommMonoid M] (g : Site → M)
    (x : RequestRow) (c : Site) :
    (∏ y : Site, g y ^ (hide x c).hidden y) = g c * ∏ y : Site, g y ^ x.hidden y := by
  simp only [hide,pow_add,prod_mul_distrib]
  rw [prod_eq_single c]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

private theorem hide_mul {M : Type} [CommMonoid M] (a b c d e f g : M) :
    a * (b * (c * d) * (e * (f * g))) = c * f * (a * (b * d * (e * g))) := by ac_rfl

private theorem mark_mul {M : Type} [CommMonoid M] (a b c d e f g h i : M) :
    a * (b * (c * d)) * (e * (f * g * (h * i))) =
    c * e * (a * b * f * g * (d * h * i)) := by ac_rfl

private theorem mark_zero {M : Type} [CommMonoidWithZero M] (a b c d e f : M)
    (h : c * e = 0) : a * (b * (c * d)) * (e * f) = 0 := by
  rw [show a * (b * (c * d)) * (e * f) = c * e * (a * b * d * f) by ac_rfl,h,zero_mul]

theorem packed_hide (t : ℕ) (x : RequestRow) (c : Site) :
    packed R b P E t (hide x c) =
      C₀ (E (t-1) c) * PinFlow.through (t,c) (F t c) * packed R b P E t x := by
  unfold packed requests localWeight
  rw [add_copy (E (t-1)) x c,add_copy (fun y => PinFlow.through (t,y) (F t y)) x c]
  simp only [hide,map_mul]
  generalize (univ : Finset Site) = s
  exact hide_mul (M := PinFlow Pin) _ _ _ _ _ _ _

theorem packed_mark (t : ℕ) (x : RequestRow) (c : Site) :
    C₀ (E (t-1) c) * (C₀ (PinFlow.marked b P t c) * (PinFlow.X (t,c) * F t c)) *
      packed R b P E t x =
      if c ∈ x.marks then 0 else packed R b P E t (showMark x c) := by
  unfold packed
  split
  next h =>
    have hm : (t,c) ∈ pinSet t x.marks := mem_image_of_mem _ h
    have hz := repeat_tag hm
    exact mark_zero _ _ _ _ _ _ hz
  next h =>
    have hm : (t,c) ∉ pinSet t x.marks := by simpa [pinSet] using h
    simp only [requests,localWeight,showMark,pinSet,image_insert,tags,prod_insert h,map_mul]
    unfold pinSet at hm
    rw [prod_insert hm]
    exact mark_mul _ _ _ _ _ _ _ _ _

#print axioms packed_hide
#print axioms packed_mark
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
/-! A finite list records routes with multiplicity. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace RequestForest
open ForestJoint ForestMass PinFlow

variable (R : ℕ → Slice) (P : Finset Pin)

def takeChild (t : ℕ) (x c : Site) (y : RequestRow) : List RequestRow :=
  if c ∈ R (t+1) then [] else
    (if (t+1,c) ∈ P then [] else [hide y c]) ++
    (if canonLeg (R t) P t x c then
      (if c ∈ y.marks then [] else [showMark y c]) else [])

def takeFork (t : ℕ) (x : Site) (required : Bool) (y : RequestRow) : List RequestRow :=
  let a := takeChild R P t x (step x false)
  let b := takeChild R P t x (step x true)
  (if required then [] else [y]) ++ a y ++ b y ++ (b y).flatMap a

variable (b : ℕ → ℚ) (E : ForestMass.Field)
local notation "K" => packed R b P E
local notation "D" => request R b P E
local notation "F" => branch R P E (labels R b P E 46)

theorem take_child (t : ℕ) (x c : Site) (y : RequestRow) :
    ((takeChild R P t x c y).map (K (t+1))).sum = D t x c * K (t+1) y := by
  unfold takeChild request
  dsimp only
  by_cases hr : c ∈ R (t+1)
  · simp [hr]
  simp only [hr,if_false,List.map_append,List.sum_append,mul_add,add_mul]
  congr 1
  · by_cases hp : (t+1,c) ∈ P <;> simp [hp,packed_hide]
  · have h := packed_mark R b P E (t+1) y c
    simp only [Nat.add_sub_cancel] at h
    by_cases hc : canonLeg (R t) P t x c <;> by_cases hm : c ∈ y.marks <;>
      simp [hc,hm,h]

theorem flat_row {α β M : Type} [Semiring M] (a : α → List β) (g : β → M)
    (f : α → M) (w : M) (h : ∀ y, ((a y).map g).sum = w * f y) (s : List α) :
    ((s.flatMap a).map g).sum = w * (s.map f).sum := by
  induction s with
  | nil => simp
  | cons y s ih => simp [h,ih,mul_add]

private theorem opt_mul {M : Type} [CommSemiring M] (a b v : M) :
    v + a * v + b * v + a * (b * v) = (1 + a) * (1 + b) * v := by ring

private theorem req_mul {M : Type} [CommSemiring M] (a b v : M) :
    0 + a * v + b * v + a * (b * v) = (a + b + a * b) * v := by ring

theorem take_fork (t : ℕ) (ht : t ≤ 44) (x : Site) (required : Bool) (y : RequestRow) :
    ((takeFork R P t x required y).map (K (t+1))).sum =
      (if required then PinFlow.through (t,x) (F t x) else F t x) * K (t+1) y := by
  unfold takeFork
  dsimp only
  rw [List.map_append,List.sum_append,
    flat_row _ _ _ _ (take_child R P b E t x (step x false))]
  simp only [List.map_append,List.sum_append,take_child]
  cases required
  · simp only [Bool.false_eq_true,if_false,List.map_singleton,List.sum_singleton,
      fork_request R b P E t ht]
    exact opt_mul _ _ _
  · simp only [if_true,List.map_nil,List.sum_nil,nonempty_request R b P E t ht]
    exact req_mul _ _ _

#print axioms take_fork
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
/-! Expand a whole date into a list of child rows, keeping distinct
routes to the same row as separate summands. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace RequestForest
open ForestMass ForestJoint PinFlow

def slots (s : Slice) (x : RequestRow) : List (Site × Bool) :=
  s.toList.map (fun y => (y,false)) ++ x.marks.toList.map (fun y => (y,false)) ++
    (univ : Finset Site).toList.flatMap (fun y => List.replicate (x.hidden y) (y,true))

private theorem flat_prod {α M : Type} [CommMonoid M] (s : List α) (f : α → List M) :
    (s.flatMap f).prod = (s.map fun x => (f x).prod).prod := by
  induction s with
  | nil => rfl
  | cons x s ih => simp [ih]

theorem slots_prod {M : Type} [CommMonoid M] (s : Slice) (x : RequestRow)
    (f g : Site → M) :
    ((slots s x).map (fun p => if p.2 then g p.1 else f p.1)).prod =
      (∏ y ∈ s, f y) * (∏ y ∈ x.marks, f y) * ∏ y : Site, g y ^ x.hidden y := by
  simp [slots,List.map_flatMap,flat_prod,Function.comp_def,mul_assoc]

variable (R : ℕ → Slice) (P : Finset Pin)

def enumerateRows (t : ℕ) : List (Site × Bool) → List RequestRow
  | [] => [pureWord ∅]
  | (x,r)::xs => (enumerateRows t xs).flatMap (takeFork R P t x r)

def routes (t : ℕ) (x : RequestRow) := enumerateRows R P t (slots (R t) x)

variable (b : ℕ → ℚ) (E : ForestMass.Field)
local notation "K" => packed R b P E
local notation "F" => branch R P E (labels R b P E 46)
local notation "G" => (fun t x => PinFlow.through (t,x) (F t x))

theorem enum_sum (t : ℕ) (ht : t ≤ 44) (s : List (Site × Bool)) :
    ((enumerateRows R P t s).map (K (t+1))).sum =
      (s.map (fun p => if p.2 then G t p.1 else F t p.1)).prod := by
  induction s with
  | nil => simp [enumerateRows,pureWord,packed,tags,pinSet,requests,localWeight]
  | cons p s ih =>
    obtain ⟨x,r⟩ := p
    rw [enumerateRows,flat_row _ _ _ _ (take_fork R P b E t ht x r),ih]
    rfl

private theorem rearrange {M : Type} [CommMonoid M] (a b c d : M) :
    a * (b * (c * d)) = b * (a * c * d) := by ac_rfl

theorem route_sum (t : ℕ) (ht : t ≤ 44) (x : RequestRow) :
    released R b P E t * requests R b P E t x =
      PinFlow.C (localWeight b P E t x) *
        ((routes R P t x).map (K (t+1))).sum := by
  rw [routes,enum_sum R P b E t ht,slots_prod _ _ (F t) (G t)]
  unfold released requests
  generalize (univ : Finset Site) = s
  exact rearrange (M := PinFlow Pin) _ _ _ _

#print axioms route_sum
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
