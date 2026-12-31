import Uniform2752InteriorBandSieveShortRef

/-!
A pruned enumeration of `shortSets`.

`chains` enumerates 5,547,227 chains and the filter keeps 42,806. The gap
of a chain only grows as arcs are added, so a branch whose gap so far exceeds
`MAXG` cannot yield, and arcs are sorted by left end, so the scan for the next
arc can stop at the first arc whose left end leaves no room.
`chainsA` enumerates 235,324 chains this way. `shortSets_eq` shows that the
filtered lists are equal, in the same order.

`chainsA` reads the arcs from a list argument. At `arcs` it is the reference
(`lo`, `hi`, `age` and `ok` unfold to the same terms). At the literal `arcsL`
(`arcs_eq`) the kernel evaluates it quickly.
-/

namespace Uniform2752InteriorBandSieveChains
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef Uniform2752InteriorBandSieveShortRef

/-! ## Arcs read from a list -/

section
variable (A : List Arc)

def loA (j : Nat) : Nat := (A.getD j (0, 0, 0, 0)).1
def hiA (j : Nat) : Nat := (A.getD j (0, 0, 0, 0)).2.1
def ageA (j : Nat) : Nat := (A.getD j (0, 0, 0, 0)).2.2.1
def hiOfA (last1 : Nat) : Nat := if last1 = 0 then 0 else hiA A (last1 - 1)
def loOf1A (last1 : Nat) : Nat := if last1 = 0 then 0 else loA A (last1 - 1) + 1
def okA (last1 prior1 : Nat) (zero : Bool) (j : Nat) : Bool :=
  decide (last1 ≤ j) && decide (max (loOf1A A last1) prior1 < loA A j + 1) && decide (hiOfA A last1 < hiA A j) &&
    !(zero && ageA A j == 0)
def childPrior1A (last1 : Nat) : Nat := if last1 = 0 then 0 else hiOfA A last1 + 1

/-- Arcs `j, j+1, …` while the left end is at most `lim`, at most `f` of them. -/
def scan (g : Nat → List (List Nat)) (lim : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => []
  | f + 1, j => if loA A j ≤ lim then g j ++ scan g lim f (j + 1) else []

/-- The chains of `chains` whose gap so far, `acc` before this state, stays at
most `MAXG` at every arc. -/
def chainsA : Nat → Nat → Nat → Bool → Nat → List (List Nat)
  | 0, _, _, _, _ => [[]]
  | d + 1, last1, prior1, zero, acc => [] :: scan A (fun j =>
      if okA A last1 prior1 zero j = true then
        (chainsA d (j + 1) (childPrior1A A last1) (zero || ageA A j == 0) (acc + (loA A j - hiOfA A last1))).map
          (j :: ·)
      else []) (hiOfA A last1 + (MAXG - acc)) (NA - last1) last1

def gapA : Nat → List Nat → Nat
  | v, [] => width - v
  | v, j :: p => (loA A j - v) + gapA (hiA A j) p

end

theorem lo_eq (j : Nat) : lo j = loA arcs j := rfl
theorem hi_eq (j : Nat) : hi j = hiA arcs j := rfl
theorem age_eq (j : Nat) : age j = ageA arcs j := rfl
theorem hiOf_eq (l : Nat) : hiOf l = hiOfA arcs l := rfl
theorem ok_eq (l p : Nat) (z : Bool) (j : Nat) : ok l p z j = okA arcs l p z j := rfl
theorem childPrior1_eq (l : Nat) : childPrior1 l = childPrior1A arcs l := rfl
theorem gap_eq : ∀ (v : Nat) (p : List Nat), gapFrom v p = gapA arcs v p
  | _, [] => rfl
  | v, j :: p => by simp only [gapFrom, gapA, gap_eq (hi j) p]; rfl

/-! ## The literal arcs -/

def arcsL : List Arc :=
  [(0, 2, 5, 0), (0, 4, 4, 0), (0, 8, 3, 0), (0, 16, 2, 0), (0, 32, 1, 0), (0, 64, 0, 0), (2, 6, 5, 1), (4, 12, 4, 1), (6, 10, 5, 2), (8, 24, 3, 1), (10, 14, 5, 3), (12, 20, 4, 2), (14, 18, 5, 4), (16, 48, 2, 1), (18, 22, 5, 5), (20, 28, 4, 3), (22, 26, 5, 6), (24, 40, 3, 2), (26, 30, 5, 7), (28, 36, 4, 4), (30, 34, 5, 8), (32, 96, 1, 1), (34, 38, 5, 9), (36, 44, 4, 5), (38, 42, 5, 10), (40, 56, 3, 3), (42, 46, 5, 11), (44, 52, 4, 6), (46, 50, 5, 12), (48, 80, 2, 2), (50, 54, 5, 13), (52, 60, 4, 7), (54, 58, 5, 14), (56, 72, 3, 4), (58, 62, 5, 15), (60, 68, 4, 8), (62, 66, 5, 16), (64, 128, 0, 1), (66, 70, 5, 17), (68, 76, 4, 9), (70, 74, 5, 18), (72, 88, 3, 5), (74, 78, 5, 19), (76, 84, 4, 10), (78, 82, 5, 20), (80, 112, 2, 3), (82, 86, 5, 21), (84, 92, 4, 11), (86, 90, 5, 22), (88, 104, 3, 6), (90, 94, 5, 23), (92, 100, 4, 12), (94, 98, 5, 24), (96, 128, 1, 2), (98, 102, 5, 25), (100, 108, 4, 13), (102, 106, 5, 26), (104, 120, 3, 7), (106, 110, 5, 27), (108, 116, 4, 14), (110, 114, 5, 28), (112, 128, 2, 4), (114, 118, 5, 29), (116, 124, 4, 15), (118, 122, 5, 30), (120, 128, 3, 8), (122, 126, 5, 31), (124, 128, 4, 16), (126, 128, 5, 32)]

theorem arcs_eq : arcs = arcsL := by decide +kernel

/-! ## The scan is a window of the range -/

section
variable (A : List Arc)

theorem scan_eq (g : Nat → List (List Nat)) (lim : Nat) : ∀ (f j : Nat),
    (∀ a b, j ≤ a → a ≤ b → b < j + f → loA A a ≤ loA A b) →
    scan A g lim f j = (List.range' j f).flatMap fun i => if loA A i ≤ lim then g i else []
  | 0, _, _ => rfl
  | f + 1, j, mono => by
    rw [scan, List.range'_succ, List.flatMap_cons]
    have ih := scan_eq g lim f (j + 1) (fun a b ha hab hb => mono a b (by omega) hab (by omega))
    split
    · rename_i h
      rw [ih]
    · rename_i h
      rw [List.nil_append]
      symm
      refine List.flatMap_eq_nil_iff.mpr fun i hi => ?_
      rw [List.mem_range'_1] at hi
      have : loA A j ≤ loA A i := mono j i (by omega) (by omega) (by omega)
      rw [if_neg (by omega)]

end

/-! ## Gap monotonicity and the pruned equality -/

theorem filter_map_cons (j : Nat) (P : List Nat → Bool) (l : List (List Nat)) :
    (l.map (j :: ·)).filter P = (l.filter fun p => P (j :: p)).map (j :: ·) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.filter_cons]
    split <;> simp [ih]

theorem flatMap_congr' {α β : Type} (f g : α → List β) : ∀ l : List α, (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..),
      flatMap_congr' f g l fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem filter_false_of (l : List (List Nat)) (P : List Nat → Bool) (h : ∀ p, P p = false) :
    l.filter P = [] := by
  simp [List.filter_eq_nil_iff, h]

theorem lo_mono : ∀ a b, a ≤ b → b < NA → loA arcs a ≤ loA arcs b := by
  intro a b hab hb
  apply Nat.le_of_not_lt
  intro h
  have := index_of_lo_lt b hb a (by omega) h
  omega

theorem getD_big {α : Type} (l : List α) (i : Nat) (d : α) (h : l.length ≤ i) : l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

theorem ok_big (l p : Nat) (z : Bool) (j : Nat) (hj : NA ≤ j) : okA arcs l p z j = false := by
  have : hiA arcs j = 0 := by
    unfold hiA
    rw [getD_big _ _ _ (by rw [arcs_length]; exact hj)]
  simp [okA, this]

theorem ok_small (l p : Nat) (z : Bool) (j : Nat) (hj : j < l) : okA arcs l p z j = false := by
  simp [okA, Nat.not_le.mpr hj]

theorem pruned : ∀ (d last1 prior1 : Nat) (zero : Bool) (acc : Nat),
    (chains d last1 prior1 zero).filter (fun p => decide (acc + gapA arcs (hiOfA arcs last1) p ≤ MAXG)) =
      (chainsA arcs d last1 prior1 zero acc).filter (fun p => decide (acc + gapA arcs (hiOfA arcs last1) p ≤ MAXG))
  | 0, _, _, _, _ => rfl
  | d + 1, last1, prior1, zero, acc => by
    rw [chains, chainsA, List.filter_cons, List.filter_cons]
    split
    · congr 1
      rw [scan_eq arcs _ _ _ _ (fun a b ha hab hb => lo_mono a b hab (by omega))]
      rw [List.filter_flatMap, List.filter_flatMap]
      -- split the full range at last1
      have hsplit : List.range NA = List.range (min last1 NA) ++ List.range' (min last1 NA) (NA - min last1 NA) := by
        rw [List.range_eq_range', List.range_eq_range']
        have := @List.range'_append 0 (min last1 NA) (NA - min last1 NA) 1
        rw [show min last1 NA + (NA - min last1 NA) = NA by omega] at this
        simpa using this.symm
      rw [hsplit, List.flatMap_append]
      have hlow : ((List.range (min last1 NA)).flatMap fun j => List.filter
          (fun p => decide (acc + gapA arcs (hiOfA arcs last1) p ≤ MAXG))
          (if ok last1 prior1 zero j = true then (chains d (j + 1) (childPrior1 last1) (zero || age j == 0)).map (j :: ·)
            else [])) = [] := by
        refine List.flatMap_eq_nil_iff.mpr fun j hj => ?_
        rw [List.mem_range] at hj
        rw [ok_eq, ok_small _ _ _ _ (by omega)]
        rfl
      rw [hlow, List.nil_append]
      by_cases hl : last1 ≤ NA
      · rw [show min last1 NA = last1 by omega]
        refine flatMap_congr' _ _ _ fun j hj => ?_
        rw [List.mem_range'_1] at hj
        have step : ∀ p, gapA arcs (hiOfA arcs last1) (j :: p) =
            (loA arcs j - hiOfA arcs last1) + gapA arcs (hiOfA arcs (j + 1)) p := by
          intro p
          rfl
        rw [ok_eq, childPrior1_eq, age_eq]
        by_cases hok : okA arcs last1 prior1 zero j = true
        · by_cases hlim : loA arcs j ≤ hiOfA arcs last1 + (MAXG - acc)
          · rw [if_pos hok, if_pos hlim, if_pos hok, filter_map_cons, filter_map_cons]
            simp only [step]
            have ih := pruned d (j + 1) (childPrior1A arcs last1) (zero || ageA arcs j == 0)
              (acc + (loA arcs j - hiOfA arcs last1))
            simp only [Nat.add_assoc] at ih ⊢
            rw [ih]
          · rw [if_pos hok, if_neg hlim, filter_map_cons]
            refine (congrArg _ (filter_false_of _ _ fun p => ?_)).trans rfl
            simp only [step, decide_eq_false_iff_not]
            omega
        · rw [if_neg hok]
          split <;> simp [hok]
      · rw [show min last1 NA = NA by omega, Nat.sub_self, show NA - last1 = 0 by omega]
        rfl
    ·
      rw [scan_eq arcs _ _ _ _ (fun a b ha hab hb => lo_mono a b hab (by omega))]
      rw [List.filter_flatMap, List.filter_flatMap]
      -- split the full range at last1
      have hsplit : List.range NA = List.range (min last1 NA) ++ List.range' (min last1 NA) (NA - min last1 NA) := by
        rw [List.range_eq_range', List.range_eq_range']
        have := @List.range'_append 0 (min last1 NA) (NA - min last1 NA) 1
        rw [show min last1 NA + (NA - min last1 NA) = NA by omega] at this
        simpa using this.symm
      rw [hsplit, List.flatMap_append]
      have hlow : ((List.range (min last1 NA)).flatMap fun j => List.filter
          (fun p => decide (acc + gapA arcs (hiOfA arcs last1) p ≤ MAXG))
          (if ok last1 prior1 zero j = true then (chains d (j + 1) (childPrior1 last1) (zero || age j == 0)).map (j :: ·)
            else [])) = [] := by
        refine List.flatMap_eq_nil_iff.mpr fun j hj => ?_
        rw [List.mem_range] at hj
        rw [ok_eq, ok_small _ _ _ _ (by omega)]
        rfl
      rw [hlow, List.nil_append]
      by_cases hl : last1 ≤ NA
      · rw [show min last1 NA = last1 by omega]
        refine flatMap_congr' _ _ _ fun j hj => ?_
        rw [List.mem_range'_1] at hj
        have step : ∀ p, gapA arcs (hiOfA arcs last1) (j :: p) =
            (loA arcs j - hiOfA arcs last1) + gapA arcs (hiOfA arcs (j + 1)) p := by
          intro p
          rfl
        rw [ok_eq, childPrior1_eq, age_eq]
        by_cases hok : okA arcs last1 prior1 zero j = true
        · by_cases hlim : loA arcs j ≤ hiOfA arcs last1 + (MAXG - acc)
          · rw [if_pos hok, if_pos hlim, if_pos hok, filter_map_cons, filter_map_cons]
            simp only [step]
            have ih := pruned d (j + 1) (childPrior1A arcs last1) (zero || ageA arcs j == 0)
              (acc + (loA arcs j - hiOfA arcs last1))
            simp only [Nat.add_assoc] at ih ⊢
            rw [ih]
          · rw [if_pos hok, if_neg hlim, filter_map_cons]
            refine (congrArg _ (filter_false_of _ _ fun p => ?_)).trans rfl
            simp only [step, decide_eq_false_iff_not]
            omega
        · rw [if_neg hok]
          split <;> simp [hok]
      · rw [show min last1 NA = NA by omega, Nat.sub_self, show NA - last1 = 0 by omega]
        rfl

theorem shortSets_eq : shortSets = (chainsA arcs MAXM 0 0 false 0).filter fun p => decide (gapA arcs 0 p ≤ MAXG) := by
  have h := pruned MAXM 0 0 false 0
  simp only [Nat.zero_add] at h
  unfold shortSets
  rw [show (fun p => decide (gapOf p ≤ MAXG)) = (fun p => decide (gapA arcs (hiOfA arcs 0) p ≤ MAXG)) from
    funext fun p => by rw [gapOf, gap_eq]; rfl]
  exact h

/-! ## Chunks by first arc -/

/-- The short sets whose first arc is `j`. -/
def chunkA (A : List Arc) (j : Nat) : List (List Nat) :=
  (if loA A j ≤ hiOfA A 0 + (MAXG - 0) then
      (if okA A 0 0 false j = true then
        (chainsA A 4 (j + 1) (childPrior1A A 0) (false || ageA A j == 0) (0 + (loA A j - hiOfA A 0))).map (j :: ·)
      else [])
    else []).filter fun p => decide (gapA A 0 p ≤ MAXG)

theorem shortSets_split : shortSets = (List.range' 0 NA).flatMap (chunkA arcs) := by
  rw [shortSets_eq]
  show List.filter _ ([] :: scan arcs _ _ (NA - 0) 0) = _
  rw [List.filter_cons, if_neg (by decide), scan_eq arcs _ _ _ _ (fun a b _ hab hb => lo_mono a b hab (by omega)),
    List.filter_flatMap, Nat.sub_zero]
  rfl

theorem chunk_big (j : Nat) (h : 24 ≤ j) : chunkA arcsL j = [] := by
  rw [← arcs_eq]
  by_cases hj : j < NA
  · have key : ∀ j < NA, 24 ≤ j → ¬ loA arcs j ≤ hiOfA arcs 0 + (MAXG - 0) := by decide +kernel
    have := key j hj h
    unfold chunkA
    rw [if_neg this]
    rfl
  · unfold chunkA
    rw [ok_big _ _ _ _ (by omega)]
    split <;> rfl

end Uniform2752InteriorBandSieveChains
