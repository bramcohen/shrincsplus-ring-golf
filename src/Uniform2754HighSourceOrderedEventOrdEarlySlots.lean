import Uniform2754HighSourceOrderedEventOrdEarlySkeleton

/-! The three retained dates have eight, nine and nine internal
boundaries. A flag exists at every window site except the forbidden
root and, at date eleven, the path itself. -/
namespace Uniform2754.EarlyReplay.Skeleton

def width (t : Nat) := if t == 11 then 8 else 9

def slots : List Nat := [0,1,2,3,4,5,2045,2046,2047,2048]

def flags (xs : List Label) : List (Nat × Nat) :=
  xs.filterMap fun
    | .flag t x => some (t,x)
    | _ => none

def states (xs : List Label) : List (Nat × Nat) :=
  xs.filterMap fun
    | .state t j => some (t,j)
    | _ => none

def complete (b : Bits) (xs : List Label) :=
  [11,12,13].all fun t =>
    (slots.all fun x => !marked b t x || (flags xs).contains (t,x)) &&
    (List.range (width t)).all fun j => (states xs).contains (t,j)

variable {xs : List Label} {b : Bits} {t : Nat}

theorem flag_mem (h : complete b xs) {x : Nat} (hx : x < 2049)
    (hm : marked b t x) : Label.flag t x ∈ xs := by
  have ht := hm
  simp only [marked,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
  have hd : t ∈ [11,12,13] := by simp; omega
  have hp : x ∈ slots := by simp [slots]; omega
  obtain ⟨ha,_⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h t hd)
  have he : (t,x) ∈ flags xs := by simpa [hm] using List.all_eq_true.mp ha x hp
  obtain ⟨z,hz,hz'⟩ := List.mem_filterMap.mp he
  cases z <;> simp at hz'
  obtain ⟨rfl,rfl⟩ := hz'
  exact hz

theorem state_mem (h : complete b xs) (hl : 11 ≤ t) (hu : t ≤ 13)
    {j : Nat} (hj : j < width t) : Label.state t j ∈ xs := by
  have hd : t ∈ [11,12,13] := by simp; omega
  obtain ⟨_,ha⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h t hd)
  have he : (t,j) ∈ states xs :=
    List.contains_iff_mem.mp (List.all_eq_true.mp ha j (List.mem_range.mpr hj))
  obtain ⟨z,hz,hz'⟩ := List.mem_filterMap.mp he
  cases z <;> simp at hz'
  obtain ⟨rfl,rfl⟩ := hz'
  exact hz

#print axioms flag_mem
#print axioms state_mem
end Uniform2754.EarlyReplay.Skeleton
