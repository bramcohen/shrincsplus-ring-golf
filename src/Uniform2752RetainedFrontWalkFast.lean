import Uniform2752RetainedFrontWalk

/-!
`C5+.1a`: Direct `168`-slot `Array Nat` main walk (`partialArr`) replacing
`partialW 320` (`53,760`-bit `Nat`) + `safeRate` (`partialW 0`).

`partialArr_eq`: for all `i < 34`, `j < 8`, `col < 21`,
`(partialArr q r caps i).getD (21 * j + col) 0 = partialRef q r caps i j col`
with zero bit-width side condition.
-/
namespace Uniform2752RetainedFrontWalkFast
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveUpperRef
open Uniform2752InteriorBandSievePacked Uniform2752InteriorBandSieveBinsTab
open Uniform2752InteriorBandSieveBinsLookup Uniform2752RetainedFrontGaps
open Uniform2752RetainedFrontWalk

set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Add `b.getD j 0 * cnt` into slot `21 * j + col` for `j < 8` and `(col, cnt) ∈ s`. -/
def addRowArr (b : List Nat) (s : List (Nat × Nat)) (acc : Array Nat) : Array Nat :=
  s.foldl (fun a p =>
    if p.1 < 21 then
      (List.range 8).foldl (fun a' j =>
        let v := b.getD j 0
        if v == 0 then a' else a'.modify (21 * j + p.1) (· + v * p.2)) a
    else a) acc

private theorem modify_getD_eq (a : Array Nat) (idx k : Nat) (f : Nat → Nat)
    (hk : k < a.size) :
    (a.modify idx f).getD k 0 = if k = idx then f (a.getD k 0) else a.getD k 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getElem?_eq_getElem hk]
  by_cases heq : idx = k
  · subst idx
    simp
  · simp [heq, Ne.symm heq]

private theorem addCol_size (b : List Nat) (col cnt : Nat) (js : List Nat) (a : Array Nat) :
    (js.foldl (fun a' j =>
      let v := b.getD j 0
      if v == 0 then a' else a'.modify (21 * j + col) (· + v * cnt)) a).size = a.size := by
  induction js generalizing a with
  | nil => rfl
  | cons j js ih =>
    simp only [List.foldl_cons]
    split
    · exact ih a
    · rw [ih, Array.size_modify]

private theorem addCol_getD (b : List Nat) (col cnt : Nat) (hcol : col < 21)
    (js : List Nat) (hnd : js.Nodup) (hlt : ∀ j ∈ js, j < 8)
    (a : Array Nat) (hsz : a.size = 168) (t : Nat) (ht : t < 168) :
    (js.foldl (fun a' j =>
      let v := b.getD j 0
      if v == 0 then a' else a'.modify (21 * j + col) (· + v * cnt)) a).getD t 0 =
    a.getD t 0 + if t % 21 = col ∧ t / 21 ∈ js then b.getD (t / 21) 0 * cnt else 0 := by
  induction js generalizing a with
  | nil => simp
  | cons j js ih =>
    obtain ⟨hj_not, hnd'⟩ := List.nodup_cons.mp hnd
    have hlt' : ∀ x ∈ js, x < 8 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons]
    by_cases hv : b.getD j 0 = 0
    · simp only [hv, beq_self_eq_true, ↓reduceIte]
      rw [ih hnd' hlt' a hsz]
      by_cases hhit : t % 21 = col ∧ t / 21 = j
      · have hnot : ¬ (t % 21 = col ∧ t / 21 ∈ js) := fun h => hj_not (hhit.2 ▸ h.2)
        rw [if_neg hnot, if_pos ⟨hhit.1, List.mem_cons.mpr (Or.inl hhit.2)⟩,
          hhit.2, hv, Nat.zero_mul]
      · have hiff : (t % 21 = col ∧ t / 21 ∈ j :: js) ↔ (t % 21 = col ∧ t / 21 ∈ js) := by
          simp only [List.mem_cons]
          constructor
          · rintro ⟨hc, rfl | hm⟩
            · exact (hhit ⟨hc, rfl⟩).elim
            · exact ⟨hc, hm⟩
          · rintro ⟨hc, hm⟩; exact ⟨hc, Or.inr hm⟩
        simp only [hiff]
    · have hne : (b.getD j 0 == 0) = false := beq_false_of_ne hv
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih hnd' hlt' _ (by rw [Array.size_modify]; exact hsz)]
      rw [modify_getD_eq a (21 * j + col) t _ (by omega)]
      by_cases hteq : t = 21 * j + col
      · have hmod : t % 21 = col := by omega
        have hdiv : t / 21 = j := by omega
        have hnot : ¬ (t % 21 = col ∧ t / 21 ∈ js) := fun h => hj_not (hdiv ▸ h.2)
        rw [if_pos hteq, if_neg hnot, if_pos ⟨hmod, List.mem_cons.mpr (Or.inl hdiv)⟩,
          Nat.add_zero, hdiv]
      · have hnot_hit : ¬ (t % 21 = col ∧ t / 21 = j) := by
          rintro ⟨hm, hd⟩; exact hteq (by omega)
        have hiff : (t % 21 = col ∧ t / 21 ∈ j :: js) ↔ (t % 21 = col ∧ t / 21 ∈ js) := by
          simp only [List.mem_cons]
          constructor
          · rintro ⟨hc, rfl | hm⟩
            · exact (hnot_hit ⟨hc, rfl⟩).elim
            · exact ⟨hc, hm⟩
          · rintro ⟨hc, hm⟩; exact ⟨hc, Or.inr hm⟩
        simp only [if_neg hteq, hiff]

theorem addRowArr_size (b : List Nat) (s : List (Nat × Nat)) (acc : Array Nat) :
    (addRowArr b s acc).size = acc.size := by
  unfold addRowArr
  induction s generalizing acc with
  | nil => rfl
  | cons p s ih =>
    simp only [List.foldl_cons]
    split
    · rw [ih, addCol_size]
    · exact ih acc

theorem addRowArr_getD (b : List Nat) :
    ∀ (s : List (Nat × Nat)), SerOK s →
      ∀ (acc : Array Nat), acc.size = 168 → ∀ (t : Nat), t < 168 →
        (addRowArr b s acc).getD t 0 = acc.getD t 0 + b.getD (t / 21) 0 * look (t % 21) s
  | [], _, acc, _, t, _ => by simp [addRowArr, look]
  | (col, cnt) :: s, ⟨hnd, hlt⟩, acc, hsz, t, ht => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hcol : col < 21 := hlt (col, cnt) (List.mem_cons_self ..)
    have hs : SerOK s := ⟨hnd.2, fun z hz => hlt z (List.mem_cons_of_mem _ hz)⟩
    simp only [addRowArr, List.foldl_cons, if_pos hcol]
    let acc' := (List.range 8).foldl (fun a' j =>
      let v := b.getD j 0
      if v == 0 then a' else a'.modify (21 * j + col) (· + v * cnt)) acc
    have hsz' : acc'.size = 168 := by
      unfold acc'
      rw [addCol_size, hsz]
    change (addRowArr b s acc').getD t 0 =
      acc.getD t 0 + b.getD (t / 21) 0 * look (t % 21) ((col, cnt) :: s)
    rw [addRowArr_getD b s hs acc' hsz' t ht]
    dsimp only [acc']
    rw [addCol_getD b col cnt hcol (List.range 8) List.nodup_range
      (fun j hj => List.mem_range.mp hj) acc hsz t ht]
    have hdiv8 : t / 21 ∈ List.range 8 := List.mem_range.mpr (by omega)
    simp only [look]
    by_cases hhit : col = t % 21
    · rw [if_pos hhit, look_none (t % 21) s (hhit ▸ hnd.1)]
      simp [hhit, hdiv8]
    · have hne : t % 21 ≠ col := Ne.symm hhit
      simp [hhit, hne]

/-- One-pass `Array Nat` walk over `keyRows`. -/
def walkArr (i n : Nat) (P0 : List (Nat × Tail)) :
    List (Nat × Tail) → List Nat → List (Nat × List (Nat × Nat)) → Array Nat → Array Nat
  | _, _, [], acc => acc
  | P, best, x :: rs, acc =>
    if i = 0 then
      walkArr i n P0 P best rs (addRowArr (bestZero P0 x.1 n) x.2 acc)
    else
      let st := adv i x.1 P best
      walkArr i n P0 st.1 st.2 rs (addRowArr st.2 x.2 acc)

theorem walkArr_size (i n : Nat) (P0 : List (Nat × Tail)) :
    ∀ (P : List (Nat × Tail)) (best : List Nat) (rs : List (Nat × List (Nat × Nat)))
      (acc : Array Nat),
      (walkArr i n P0 P best rs acc).size = acc.size
  | _, _, [], _ => rfl
  | P, best, x :: rs, acc => by
    simp only [walkArr]
    split
    · rw [walkArr_size, addRowArr_size]
    · rw [walkArr_size, addRowArr_size]

private theorem walkArr_zero_getD (n : Nat) (P0 P : List (Nat × Tail)) (best : List Nat) :
    ∀ (rs : List (Nat × List (Nat × Nat))), (∀ x ∈ rs, SerOK x.2) →
      ∀ (acc : Array Nat), acc.size = 168 → ∀ (t : Nat), t < 168 →
        (walkArr 0 n P0 P best rs acc).getD t 0 =
          acc.getD t 0 + (rs.map fun x => (bestZero P0 x.1 n).getD (t / 21) 0 * look (t % 21) x.2).sum
  | [], _, acc, _, t, _ => by simp [walkArr]
  | x :: rs, hser, acc, hsz, t, ht => by
    simp only [walkArr, ↓reduceIte, List.map_cons, List.sum_cons]
    have hx : SerOK x.2 := hser x (List.mem_cons_self ..)
    have hrs : ∀ y ∈ rs, SerOK y.2 := fun y hy => hser y (List.mem_cons_of_mem _ hy)
    rw [walkArr_zero_getD n P0 P best rs hrs _ (by rw [addRowArr_size]; exact hsz) t ht]
    rw [addRowArr_getD _ x.2 hx acc hsz t ht, Nat.add_assoc]

private theorem walkArr_pos_getD (i n : Nat) (hi0 : i ≠ 0) (P0 : List (Nat × Tail)) (hP0 : Dec P0) :
    ∀ (L : Nat) (rs : List (Nat × List (Nat × Nat))),
      LowDesc L rs → (∀ x ∈ rs, SerOK x.2) →
      ∀ (acc : Array Nat), acc.size = 168 → ∀ (t : Nat), t < 168 →
        (walkArr i n P0 (P0.dropWhile (fun e => decide (L ≤ e.1)))
          ((P0.takeWhile (fun e => decide (L ≤ e.1))).foldl (stepF i) (List.replicate n 0))
          rs acc).getD t 0 =
        acc.getD t 0 + (rs.map fun x =>
          (bestAt i P0 x.1 n).getD (t / 21) 0 * look (t % 21) x.2).sum
  | _, [], _, _, acc, _, t, _ => by simp [walkArr]
  | L, x :: rs, ⟨hxL, hrsD⟩, hser, acc, hsz, t, ht => by
    simp only [walkArr, if_neg hi0, List.map_cons, List.sum_cons]
    have hx : SerOK x.2 := hser x (List.mem_cons_self ..)
    have hrs : ∀ y ∈ rs, SerOK y.2 := fun y hy => hser y (List.mem_cons_of_mem _ hy)
    have hp : ∀ e : Nat × Tail, decide (L ≤ e.1) = true → decide (x.1 ≤ e.1) = true := by
      intro e he
      simp only [decide_eq_true_eq] at he ⊢
      omega
    have hadv : adv i x.1 (P0.dropWhile (fun e => decide (L ≤ e.1)))
        ((P0.takeWhile (fun e => decide (L ≤ e.1))).foldl (stepF i) (List.replicate n 0)) =
        (P0.dropWhile (fun e => decide (x.1 ≤ e.1)),
          (P0.takeWhile (fun e => decide (x.1 ≤ e.1))).foldl (stepF i) (List.replicate n 0)) := by
      rw [adv_eq, ← dropWhile_split _ _ hp P0, ← List.foldl_append, ← takeWhile_split _ _ hp P0]
    rw [hadv]
    have hbest : (P0.takeWhile (fun e => decide (x.1 ≤ e.1))).foldl (stepF i) (List.replicate n 0) =
        bestAt i P0 x.1 n := by
      rw [takeWhile_filter x.1 P0 hP0]
      rfl
    rw [walkArr_pos_getD i n hi0 P0 hP0 x.1 rs hrsD hrs _ (by rw [addRowArr_size]; exact hsz) t ht]
    rw [addRowArr_getD _ x.2 hx acc hsz t ht, hbest, Nat.add_assoc]

/-- One key of the `Array Nat` walk. -/
noncomputable def keyArr (q r : Nat) (caps : List Nat) (i M eta' : Nat) (acc : Array Nat) : Array Nat :=
  let P := profilesF q r caps M eta'
  if P.isEmpty then acc else
    walkArr i (CUT + 1 - min i CUT) P P
      (List.replicate (CUT + 1 - min i CUT) 0) (keyRows (binsD i) M eta') acc

theorem keyArr_size (q r : Nat) (caps : List Nat) (i M eta' : Nat) (acc : Array Nat) :
    (keyArr q r caps i M eta' acc).size = acc.size := by
  unfold keyArr
  dsimp only
  split
  · rfl
  · exact walkArr_size ..

theorem keyArr_getD (q r : Nat) (caps : List Nat) (i : Nat) (hi : i < 34)
    (M e : Nat) (hM : M < 34) (he : e < 3) (acc : Array Nat) (hsz : acc.size = 168)
    (t : Nat) (ht : t < 168) :
    (keyArr q r caps i M e acc).getD t 0 = acc.getD t 0 + refKey q r caps i M e t := by
  unfold keyArr refKey
  rw [profilesF_eq q r caps M e hM he]
  obtain ⟨hP, hlt⟩ := profilesF_dec q r caps M e hM he
  have hd := desc_lows 129 _ 0 (good_spec i (binsD i) (binsD_good i hi) M e 0 hM he (by decide)).1
  by_cases hE : (profilesF q r caps M e).isEmpty = true
  · simp [hE]
  · simp only [if_neg hE]
    have hc : t % 21 < 21 := Nat.mod_lt _ (by decide)
    have hD := (good_spec i (binsD i) (binsD_good i hi) M e (t % 21) hM he hc).1
    have hR : ∀ B : Nat → Nat, ((List.range 129).map fun low => B low * bins i M e low (t % 21)).sum =
        ((keyRows (binsD i) M e).map fun x => B x.1 * look (t % 21) x.2).sum := by
      intro B
      rw [List.map_congr_left (fun low hl => by
        rw [bins_of_good i (binsD i) (binsD_good i hi) M e low (t % 21) hi hM he hc (List.mem_range.mp hl)])]
      unfold binsLook
      rw [sum_look B 129 _ hD]
      unfold colRow
      rw [List.map_map]
      rfl
    by_cases hi0 : i = 0
    · subst hi0
      rw [walkArr_zero_getD _ _ _ _ _ (ser_ok 0 hi M e) acc hsz t ht]
      simp only [↓reduceIte]
      rw [hR (fun low => (bestZero (profilesF q r caps M e) low (CUT + 1 - min 0 CUT)).getD
        (t / 21) 0)]
    · have hdrop : (profilesF q r caps M e).dropWhile (fun x => decide (129 ≤ x.1)) =
          profilesF q r caps M e := by
        cases hlist : profilesF q r caps M e with
        | nil => rfl
        | cons a l =>
          have ha : a.1 < 129 := hlt a (hlist ▸ List.mem_cons_self ..)
          simp [List.dropWhile_cons, Nat.not_le.mpr ha]
      have htake : (profilesF q r caps M e).takeWhile (fun x => decide (129 ≤ x.1)) = [] := by
        cases hlist : profilesF q r caps M e with
        | nil => rfl
        | cons a l =>
          have ha : a.1 < 129 := hlt a (hlist ▸ List.mem_cons_self ..)
          simp [List.takeWhile_cons, Nat.not_le.mpr ha]
      have hwalk := walkArr_pos_getD i (CUT + 1 - min i CUT) hi0
        (profilesF q r caps M e) hP 129 (keyRows (binsD i) M e) hd (ser_ok i hi M e) acc hsz t ht
      rw [hdrop, htake, List.foldl_nil] at hwalk
      rw [hwalk]
      simp only [if_neg hi0]
      rw [hR (fun low => (bestAt i (profilesF q r caps M e) low (CUT + 1 - min i CUT)).getD
        (t / 21) 0)]

/-- Direct `168`-slot `Array Nat` main walk (`C5+.1a`), replacing `partialW 320` + `safeRate`. -/
noncomputable def partialArr (q r : Nat) (caps : List Nat) (i : Nat) : Array Nat :=
  (List.range 34).foldl (fun acc M =>
    (List.range 3).foldl (fun a e => keyArr q r caps i M e a) acc)
    (Array.replicate 168 0)

private theorem foldl_keyArr_inner (q r : Nat) (caps : List Nat) (i : Nat) (hi : i < 34)
    (M : Nat) (hM : M < 34) :
    ∀ (es : List Nat), (∀ e ∈ es, e < 3) →
      ∀ (acc : Array Nat), acc.size = 168 → ∀ (t : Nat), t < 168 →
        (es.foldl (fun a e => keyArr q r caps i M e a) acc).size = 168 ∧
        (es.foldl (fun a e => keyArr q r caps i M e a) acc).getD t 0 =
          acc.getD t 0 + (es.map fun e => refKey q r caps i M e t).sum
  | [], _, acc, hsz, _, _ => ⟨hsz, by simp⟩
  | e :: es, hes, acc, hsz, t, ht => by
    have he : e < 3 := hes e (List.mem_cons_self ..)
    have hes' : ∀ x ∈ es, x < 3 := fun x hx => hes x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hsz' : (keyArr q r caps i M e acc).size = 168 := by rw [keyArr_size]; exact hsz
    obtain ⟨hsz'', hget⟩ := foldl_keyArr_inner q r caps i hi M hM es hes' _ hsz' t ht
    exact ⟨hsz'', by rw [hget, keyArr_getD q r caps i hi M e hM he acc hsz t ht, Nat.add_assoc]⟩

private theorem foldl_keyArr_outer (q r : Nat) (caps : List Nat) (i : Nat) (hi : i < 34) :
    ∀ (Ms : List Nat), (∀ M ∈ Ms, M < 34) →
      ∀ (acc : Array Nat), acc.size = 168 → ∀ (t : Nat), t < 168 →
        (Ms.foldl (fun a M => (List.range 3).foldl (fun a' e => keyArr q r caps i M e a') a) acc).getD t 0 =
          acc.getD t 0 + (Ms.map fun M => ((List.range 3).map fun e => refKey q r caps i M e t).sum).sum
  | [], _, _, _, _, _ => by simp
  | M :: Ms, hMs, acc, hsz, t, ht => by
    have hM : M < 34 := hMs M (List.mem_cons_self ..)
    have hMs' : ∀ x ∈ Ms, x < 34 := fun x hx => hMs x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    obtain ⟨hsz', hget'⟩ := foldl_keyArr_inner q r caps i hi M hM (List.range 3)
      (fun e he => List.mem_range.mp he) acc hsz t ht
    rw [foldl_keyArr_outer q r caps i hi Ms hMs' _ hsz' t ht, hget', Nat.add_assoc]

/-- Exact bridge theorem (`C5+.1a`): every slot `21 * j + col` of `partialArr q r caps i`
equals `partialRef q r caps i j col`, with zero bit-width side condition. -/
theorem partialArr_eq (q r : Nat) (caps : List Nat) (i : Nat) (hi : i < 34)
    (j col : Nat) (hj : j < 8) (hcol : col < 21) :
    (partialArr q r caps i).getD (21 * j + col) 0 = partialRef q r caps i j col := by
  have ht : 21 * j + col < 168 := by omega
  have hsz : (Array.replicate 168 0).size = 168 := Array.size_replicate ..
  have h := foldl_keyArr_outer q r caps i hi (List.range 34) (fun M hM => List.mem_range.mp hM)
    (Array.replicate 168 0) hsz (21 * j + col) ht
  have h0 : (Array.replicate 168 0).getD (21 * j + col) 0 = 0 := by
    simp [Array.getD, ht]
  unfold partialArr
  rw [h, h0, Nat.zero_add]
  have hdiv : (21 * j + col) / 21 = j := by omega
  have hmod : (21 * j + col) % 21 = col := by omega
  simp only [refKey, partialRef, hdiv, hmod]

#print axioms addRowArr_getD
#print axioms keyArr_getD
#print axioms partialArr_eq
end Uniform2752RetainedFrontWalkFast
