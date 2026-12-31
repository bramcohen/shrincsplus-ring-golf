import Uniform2752RetainedSelectionCheck

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
set_option autoImplicit false

abbrev Exponents := List ℕ
abbrev Entries := List (ℕ × Exponents)
abbrev Indexed := List (ℕ × ℕ)
abbrev RawTab := List (List ℕ × Entries)
abbrev IndexTab := List (List ℕ × Indexed)

def decodeCol (D : Array Exponents) (L : Indexed) : Entries :=
  L.map fun p => (p.1,D[p.2]?.getD [])
def decodeTab (D : Array Exponents) (T : IndexTab) : RawTab :=
  T.map fun p => (p.1,decodeCol D p.2)
def indexCol (V : Array ℕ) (L : Indexed) :=
  (L.map fun p => p.1 * V[p.2]?.getD 1).sum

theorem index_eq (Y : Fin 8 → ℕ) (D : Array Exponents) (L : Indexed) :
    indexCol (D.map (mono Y)) L = colN Y (decodeCol D L) := by
  unfold indexCol colN decodeCol
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, Array.getElem?_map]
  cases h : D[x.2]? with
  | none => simp [mono, prod8]
  | some ex => rfl

#print axioms index_eq

def shortTab (V : Array ℕ) (T : IndexTab) (e j : ℕ) (b : Bool) (s : ℕ) :=
  decide (dated e j b s * 2^97 ≤ (price e j b).price s * donor e j b s 0) &&
  decide (dated e j b (s+1) * 2^97 ≤ (price e j b).price s * donor e j b s 1) &&
  T.all fun p =>
    if p.1.sum = 0 then
      decide ((dated e j b s + dated e j b (s+1)) * 2^128 + indexCol V p.2 ≤
        (price e j b).price s * 2^56)
    else p.2.isEmpty ||
      decide (indexCol V p.2 * 2^(88 + 25 * p.1.sum) ≤
        (price e j b).price s * marks e j b s p.1 * 2^144)

theorem short_eq (D : Array Exponents) (T : IndexTab) (e j : ℕ) (b : Bool) (s : ℕ) :
    shortTab (D.map (mono (askY e j b s))) T e j b s =
      rowTab (decodeTab D T) e j b s := by
  unfold shortTab rowTab decodeTab
  rw [List.all_map]
  refine congrArg (Bool.and _) ?_
  apply congrArg (fun f => T.all f)
  funext p
  simp only [Function.comp_apply, index_eq]
  by_cases hz : p.1.sum = 0
  · simp only [hz, if_true]
  · cases hp : p.2 with
    | nil => simp [hz, colN, decodeCol]
    | cons x xs => simp [hz]

#print axioms short_eq

open Contacts Contacts.Sieve Contacts.Sieve.Small.FirstBooks
open Uniform2752InteriorBandTariffCheck (TK)
open Uniform2752InteriorBandTariff (Terms)

def dictionary (T : Terms) := (T.map fun t => expo t.1).toArray
def makeCol (k : List ℕ) : ℕ → Terms → Indexed
  | _, [] => []
  | i, t :: ts =>
    let rest := makeCol k (i+1) ts
    if leList k (expo t.1) then (coef k t,i) :: rest else rest
def makeTab (T : Terms) : IndexTab :=
  (comps 8 4).map fun k => (k,makeCol k 0 T)

theorem decode_make (D : Array Exponents) (k : List ℕ) (T : Terms) (i : ℕ)
    (h : ∀ j, j < T.length → D[i+j]? = (T.map fun t => expo t.1)[j]?) :
    decodeCol D (makeCol k i T) = entriesOf T k := by
  induction T generalizing i with
  | nil => rfl
  | cons t ts ih =>
    have head : D[i]? = some (expo t.1) := by
      simpa using h 0 (by simp)
    have tail := ih (i+1) (by
      intro j hj
      rw [show i+1+j = i+(j+1) by omega]
      simpa using h (j+1) (by simpa using hj))
    unfold decodeCol entriesOf at tail ⊢
    cases test : leList k (expo t.1) <;>
      simp [makeCol, List.filterMap_cons, test, head, tail]

#print axioms decode_make

theorem decode_table (T : Terms) :
    decodeTab (dictionary T) (makeTab T) = table T := by
  unfold decodeTab makeTab table
  rw [List.map_map]
  apply List.map_congr_left
  intro k _
  have hk := decode_make (dictionary T) k T 0 (by
    intro j _
    simp [dictionary])
  simp only [Function.comp_apply, hk]

#print axioms decode_table

theorem selection_index {e j : ℕ} {b : Bool} {s : ℕ} {T : Terms}
    (hT : FirstCover.Refresh.termList TK 29 Wave.cap29 Q29.u Q29.d s = T)
    (hs : small T = true)
    (hr : shortTab ((dictionary T).map (mono (askY e j b s))) (makeTab T) e j b s = true) :
    Selection e j b s := by
  rw [short_eq, decode_table] at hr
  exact selection_of hT rfl hs hr

#print axioms selection_index

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
