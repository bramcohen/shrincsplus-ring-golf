import Uniform2754CarrierSlotPacketPoly

/-! The sorted recursion carries r! at remaining allowance r.
Admitting m labels spends the factor choose(r,m) * m!. -/
namespace Uniform2754.CarrierSlot
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 2100000
variable {u : Rule} {t : ℕ → Ticks}

structure Bounded (u : Rule) : Prop where
  valid : u.valid
  cut_pos : 0 < u.cut
  stop : ∀ j r g l, u.stop j r g = some l → l ≤ 3
  go : ∀ j r g, u.ready j g = true → u.stop j r g = none → j < u.cut

def sortedPoly (u : Rule) (t : ℕ → Ticks) : ℕ → ℕ → ℕ → ℕ → ℕ[X]
  | 0,_,_,_ => 0
  | fuel+1,j,r,g => if u.ready j g then
      match u.stop j r g with
      | some l => C (r.factorial * base^(3-l)) * packetPoly u t j l g
      | none => ∑ m ∈ range (r+1), if m=0 ∨ (m-1)*u.capacity j < g then
          block (u.rate j) (t j) m (r.choose m)
            (sortedPoly u t fuel (nextGrade j r m) (r-m) (g-m*u.capacity j))
        else 0
    else 0

theorem addGroup_price (p : Part) (y : Entry) {r m : ℕ} (le : m ≤ r) :
    (entryView r).weight (addGroup p y) =
      (r.choose m : ℚ) * ((m.factorial : ℚ) * partUnits p) * (entryView (r-m)).weight y := by
  simp only [entryView,addGroup,units_cons]
  rw [← Nat.choose_mul_factorial_mul_factorial le,Nat.cast_mul,Nat.cast_mul]
  ring

theorem sorted_le (matchRate : Matches u t) (ok : Bounded u) (fuel j r g : ℕ) :
    Envelope (entryView r) (sorted u fuel j r g) (sortedPoly u t fuel j r g) := by
  induction fuel generalizing j r g with
  | zero => exact empty _ _
  | succ fuel ih =>
    rw [sorted,sortedPoly]
    by_cases ready : u.ready j g = true
    · rw [if_pos ready,if_pos ready]
      cases e : u.stop j r g with
      | some l => exact finish_le matchRate ok.valid j r g l (ok.stop _ _ _ _ e)
      | none =>
        have low := ok.go _ _ _ ready e
        apply ranges
        intro m hm
        by_cases take : m=0 ∨ (m-1)*u.capacity j < g
        · rw [if_pos take,if_pos take]
          exact block_le (ih _ _ _) addGroup (matchRate j low).1 (matchRate j low).2
            (fun p y => degree_cons p y.parts)
            (fun p _ y _ => (addGroup_price p y (Nat.le_of_lt_succ hm)).le)
        rw [if_neg take,if_neg take]
        exact empty _ _
    rw [if_neg ready,if_neg ready]
    exact empty _ _

def directPoly (u : Rule) (t : ℕ → Ticks) (r g : ℕ) : ℕ[X] :=
  if 0 < g ∧ ¬(u.ready 1 g = true ∧ u.stop 1 r g = some 0) then
    block (u.rate 0) (t 0) 1 (r.factorial * base^3) 1
  else 0

theorem direct_le (matchRate : Matches u t) (ok : Bounded u) (r g : ℕ) :
    Envelope (entryView r) (direct u r g) (directPoly u t r g) := by
  unfold direct directPoly
  split
  · rw [choices,List.map_map,block]
    have eq {α β : Type} (f : α → β) (xs : List α) :
        xs.map f = xs.flatMap (fun x => [f x]) := by induction xs <;> simp_all
    rw [eq]
    apply ranges
    intro y hy
    rw [mul_one]
    have match0 := matchRate 0 ok.cut_pos
    let p := splitPart (u.rate 0) 1 y
    have charge : partUnits p = (ticks (t 0) 1 y : ℚ) := by
      simpa [p] using tick_eq match0.1 match0.2 (Nat.le_of_lt_succ hy)
    change Envelope (entryView r) [⟨none,[p],1⟩]
      (C (r.factorial * base^3 * ticks (t 0) 1 y) * X ^ partPos p)
    have deg : (entryView r).degree ⟨none,[p],1⟩ = partPos p := by
      simp [entryView,degree,marks,early,returns,partPos]
    rw [← deg]
    apply single
    simp only [entryView,units_cons,Nat.cast_mul,Nat.cast_pow,charge]
    simp [units,price,returns]
  exact empty _ _

def menuPoly (u : Rule) (t : ℕ → Ticks) (r g : ℕ) :=
  directPoly u t r g + sortedPoly u t (u.cut+r+1) 1 r g

theorem menu_le (matchRate : Matches u t) (ok : Bounded u) (r g : ℕ) :
    Envelope (entryView r) (menu u r g) (menuPoly u t r g) :=
  (direct_le matchRate ok r g).append (sorted_le matchRate ok _ _ _ _)

#print axioms menu_le
end
end Uniform2754.CarrierSlot
