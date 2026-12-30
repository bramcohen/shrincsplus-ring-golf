import Uniform2752InteriorJ3KeyBound

/-! `partialRef` from the packed run over all keys (InteriorLoadBound2752
section 5.1). `runKeys` sweeps every key `(M, eta)` with `M < 34`, `eta < 3`
into packed column accumulators. `partial_le`: when the run succeeds and the
count check `2^V * cnt col < 2^W` passes, lane `r` of column `col`, row `jj`
bounds `partialRef q r caps i jj col` from above, for every rate `r` of the
pack. -/

namespace Uniform2752InteriorJ3
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveRef
open Uniform2752InteriorBandSievePacked Uniform2752InteriorBandSieveBinsTab
open Uniform2752InteriorBandSieveBinsLookup

theorem pk_lane (W : Nat) : ∀ (xs : List Nat), Fits W xs → ∀ k, (pk W xs / 2 ^ (W * k)) % 2 ^ W = xs.getD k 0 := by
  intro xs
  induction xs with
  | nil => intro _ k; simp [pk]
  | cons x xs ih =>
    intro hf k
    have hx : x < 2 ^ W := hf x (by simp)
    have hxs : Fits W xs := fun y hy => hf y (by simp [hy])
    cases k with
    | zero => simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, pk]; rw [pk_mod W x _ hx]; rfl
    | succ k =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (W * k)), ← Nat.div_div_eq_div_mul]
      simp only [pk]
      rw [pk_div W x _ hx, ih hxs k]
      rfl

def keysL : List (Nat × Nat) := (List.range 34).flatMap fun M => (List.range 3).map fun e => (M, e)

theorem sum_flat (f : Nat → Nat → Nat) (l1 l2 : List Nat) :
    ((l1.flatMap fun a => l2.map fun b => (a, b)).map fun k => f k.1 k.2).sum =
      (l1.map fun a => (l2.map fun b => f a b).sum).sum := by
  induction l1 with
  | nil => rfl
  | cons a l1 ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_map]; rfl

/-- One summand of `partialRef`. -/
def summand (q r : Nat) (caps : List Nat) (i j col M eta' : Nat) : Nat :=
  let n := CUT + 1 - min i CUT
  let P := profilesFor q r caps M eta'
  if P.isEmpty then 0 else
  ((List.range 129).map fun low =>
    let best := if i = 0 then bestZero P low n else bestAt i P low n
    best.getD j 0 * bins i M eta' low col).sum

theorem partialRef_eq (q r : Nat) (caps : List Nat) (i j col : Nat) :
    partialRef q r caps i j col = (keysL.map fun k => summand q r caps i j col k.1 k.2).sum := by
  rw [keysL, sum_flat]; rfl

theorem summand_le (q r : Nat) (caps : List Nat) (i j col M eta' X : Nat)
    (h : ((List.range 129).map fun low =>
      (if i = 0 then bestZero (profilesFor q r caps M eta') low (CUT + 1 - min i CUT)
        else bestAt i (profilesFor q r caps M eta') low (CUT + 1 - min i CUT)).getD j 0 * bins i M eta' low col).sum ≤ X) :
    summand q r caps i j col M eta' ≤ X := by
  unfold summand
  dsimp only
  by_cases hP : (profilesFor q r caps M eta').isEmpty = true
  · rw [if_pos hP]; exact Nat.zero_le _
  · rw [if_neg hP]; exact h

/-- The packed step of one key. -/
def keyStep (W NL n : Nat) (i : Nat) (rows : List (Nat × List (Nat × Nat))) (full : List (Nat × List Nat))
    (acc : List (List Nat)) : List (List Nat) :=
  if i = 0 then sweepZ acc rows full else sweepK W NL n rows full acc

noncomputable def runKeys (W V : Nat) (menu R : List Nat) (q caps0 i : Nat) :
    List (Nat × Nat) → List (List Nat) → Option (List (List Nat))
  | [], acc => some acc
  | (M, e) :: ks, acc =>
    match entriesP W V menu R q caps0 i M e with
    | some full => runKeys W V menu R q caps0 i ks
        (keyStep W R.length (CUT + 1 - min i CUT) i (keyRows (binsD i) M e) full acc)
    | none => none

/-- The column weight of all keys. -/
noncomputable def cnt (i col : Nat) (ks : List (Nat × Nat)) : Nat :=
  (ks.map fun k => ((keyRows (binsD i) k.1 k.2).map fun x => cntSum col x.2).sum).sum

theorem refB_packs (W V n : Nat) (hW : 1 < W) (hV : V + 1 ≤ W) (R : List Nat) (LV : Nat → Nat → List Nat)
    (full : List (Nat × List Nat)) (hfull : ∀ e ∈ full, Packs W V n R e.2 fun r => LV r e.1) (low : Nat) :
    Packs W V n R (absorbP W R.length (List.replicate n 0) (full.filter fun e => decide (low ≤ e.1)))
      fun r => refB n LV full r low := by
  have := absorb_spec W V n hW hV R LV (full.filter fun e => decide (low ≤ e.1)) _ _ (packs_zero W V n R)
    fun e he => hfull e (List.mem_of_mem_filter he)
  exact this

theorem refZ_lt (W V n : Nat) (R : List Nat) (LV : Nat → Nat → List Nat)
    (full : List (Nat × List Nat)) (hfull : ∀ e ∈ full, Packs W V n R e.2 fun r => LV r e.1) (low r : Nat)
    (hr : r ∈ R) (jj : Nat) (hj : jj < n) : (refZ n LV full r low).getD jj 0 < 2 ^ V := by
  unfold refZ
  split
  · next e he => exact (hfull e (List.mem_of_find?_eq_some he)).bound r hr jj hj
  · exact (packs_zero W V n R).bound r hr jj hj

theorem rows_bound (f : Nat → Nat) (V col : Nat) (hf : ∀ low, f low < 2 ^ V) :
    ∀ rows : List (Nat × List (Nat × Nat)),
      (rows.map fun x => f x.1 * cntSum col x.2).sum ≤ 2 ^ V * (rows.map fun x => cntSum col x.2).sum := by
  intro rows
  induction rows with
  | nil => exact Nat.le_refl _
  | cons x rows ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (hf x.1).le) ih

theorem runKeys_spec (W V : Nat) (hW : 1 < W) (hV : V + 1 ≤ W) (menu R : List Nat) (hR : ∀ r ∈ R, r < 61)
    (q : Nat) (caps : List Nat) (i : Nat) (hi : i < 34) :
    ∀ (ks : List (Nat × Nat)), (∀ k ∈ ks, k.1 < 34 ∧ k.2 < 3) →
    ∀ (acc out : List (List Nat)) (S : Nat → Nat → Nat → Nat),
    AccPacks W (CUT + 1 - min i CUT) 21 R acc S →
    runKeys W V menu R q (caps.getD 0 0) i ks acc = some out →
    ∃ T : Nat → Nat → Nat → Nat, AccPacks W (CUT + 1 - min i CUT) 21 R out T ∧
      (∀ r col jj, col < 21 → S r col jj + (ks.map fun k => summand q r caps i jj col k.1 k.2).sum ≤ T r col jj) ∧
      (∀ r ∈ R, ∀ col jj, jj < CUT + 1 - min i CUT → T r col jj ≤ S r col jj + 2 ^ V * cnt i col ks) := by
  intro ks
  induction ks with
  | nil =>
    intro _ acc out S hA h
    cases h
    exact ⟨S, hA, fun r col jj _ => by simp, fun r _ col jj _ => by simp [cnt]⟩
  | cons k ks ih =>
    intro hks acc out S hA h
    obtain ⟨M, e⟩ := k
    have hk := hks (M, e) (by simp)
    simp only at hk
    unfold runKeys at h
    split at h
    · next full hfe =>
      obtain ⟨hg, hfull⟩ := entriesP_spec W V (by omega) menu R q (caps.getD 0 0) i M e hR full hfe
      have hdesc := full_desc full _ hg (keyGaps_desc q (caps.getD 0 0) M e)
      have hdr : DescRows 129 (keyRows (binsD i) M e) :=
        descRows_of (keyRows (binsD i) M e) 0 129 (good_spec i (binsD i) (binsD_good i hi) M e 0 hk.1 hk.2 (by decide)).1
      by_cases i0 : i = 0
      · subst i0
        have hA' := sweepZ_spec W V (CUT + 1 - min 0 CUT) 21 R (keyLV q (caps.getD 0 0) 0 M e) full hfull (keyRows (binsD 0) M e) acc S hA
        have hstep : keyStep W R.length (CUT + 1 - min 0 CUT) 0 (keyRows (binsD 0) M e) full acc = sweepZ acc (keyRows (binsD 0) M e) full := if_pos rfl
        rw [hstep] at h
        obtain ⟨T, hT, h1, h2⟩ := ih (fun k hk' => hks k (by simp [hk'])) _ out _ hA' h
        refine ⟨T, hT, fun r col jj hcol => ?_, fun r hr col jj hj => ?_⟩
        · have := h1 r col jj hcol
          have hin : summand q r caps 0 jj col M e ≤
              ((keyRows (binsD 0) M e).map fun x => (refZ (CUT + 1 - min 0 CUT) (keyLV q (caps.getD 0 0) 0 M e) full r x.1).getD jj 0 * cntSum col x.2).sum := by
            exact summand_le _ _ _ _ _ _ _ _ _ (inner_le_zero q r caps M e jj col hk.1 hk.2 hcol full hg)
          simp only [List.map_cons, List.sum_cons]
          omega
        · have := h2 r hr col jj hj
          have hb := rows_bound (fun low => (refZ (CUT + 1 - min 0 CUT) (keyLV q (caps.getD 0 0) 0 M e) full r low).getD jj 0) V col
            (fun low => refZ_lt W V (CUT + 1 - min 0 CUT) R _ full hfull low r hr jj hj) (keyRows (binsD 0) M e)
          simp only [cnt, List.map_cons, List.sum_cons] at this ⊢
          rw [Nat.mul_add]
          omega
      · have hA' := sweepK_spec W V (CUT + 1 - min i CUT) 21 hW hV R (keyLV q (caps.getD 0 0) i M e) full hdesc hfull (keyRows (binsD i) M e) hdr acc S hA
        have hstep : keyStep W R.length (CUT + 1 - min i CUT) i (keyRows (binsD i) M e) full acc = sweepK W R.length (CUT + 1 - min i CUT) (keyRows (binsD i) M e) full acc := if_neg i0
        rw [hstep] at h
        obtain ⟨T, hT, h1, h2⟩ := ih (fun k hk' => hks k (by simp [hk'])) _ out _ hA' h
        refine ⟨T, hT, fun r col jj hcol => ?_, fun r hr col jj hj => ?_⟩
        · have := h1 r col jj hcol
          have hin : summand q r caps i jj col M e ≤
              ((keyRows (binsD i) M e).map fun x => (refB (CUT + 1 - min i CUT) (keyLV q (caps.getD 0 0) i M e) full r x.1).getD jj 0 * cntSum col x.2).sum := by
            exact summand_le _ _ _ _ _ _ _ _ _ (inner_le q r caps i M e jj col (by omega) hi hk.1 hk.2 hcol full hg)
          simp only [List.map_cons, List.sum_cons]
          omega
        · have := h2 r hr col jj hj
          have hb := rows_bound (fun low => (refB (CUT + 1 - min i CUT) (keyLV q (caps.getD 0 0) i M e) full r low).getD jj 0) V col
            (fun low => (refB_packs W V (CUT + 1 - min i CUT) hW hV R _ full hfull low).bound r hr jj hj) (keyRows (binsD i) M e)
          simp only [cnt, List.map_cons, List.sum_cons] at this ⊢
          rw [Nat.mul_add]
          omega
    · cases h

/-- The packed run for one `i`. -/
noncomputable def partialP (W V : Nat) (menu R : List Nat) (q caps0 i : Nat) : Option (List (List Nat)) :=
  runKeys W V menu R q caps0 i keysL (List.replicate 21 (List.replicate (CUT + 1 - min i CUT) 0))

theorem accPacks_zero (W n : Nat) (R : List Nat) :
    AccPacks W n 21 R (List.replicate 21 (List.replicate n 0)) fun _ _ _ => 0 := by
  have z : ∀ jj, (List.replicate n 0).getD jj 0 = 0 := fun jj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  have g : ∀ col < 21, (List.replicate 21 (List.replicate n 0)).getD col [] = List.replicate n 0 := by
    intro col hc
    rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_replicate]
  refine ⟨by simp, fun col hc => by rw [g col hc]; simp, fun col hc jj _ => ?_⟩
  rw [g col hc, z, pk_zeros]
  intro x hx; simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl

/-- `partialRef` at a rate of the pack is at most the extracted lane. -/
theorem partial_le (W V : Nat) (hW : 1 < W) (hV : V + 1 ≤ W) (menu R : List Nat) (hR : ∀ r ∈ R, r < 61)
    (q : Nat) (caps : List Nat) (i : Nat) (hi : i < 34) (out : List (List Nat))
    (h : partialP W V menu R q (caps.getD 0 0) i = some out) (col : Nat) (hcol : col < 21)
    (hc : 2 ^ V * cnt i col keysL < 2 ^ W) (idx : Nat) (hidx : idx < R.length)
    (jj : Nat) (hj : jj < CUT + 1 - min i CUT) :
    partialRef q (R.getD idx 0) caps i jj col ≤
      ((out.getD col []).getD jj 0 / 2 ^ (W * idx)) % 2 ^ W := by
  have hk : ∀ k ∈ keysL, k.1 < 34 ∧ k.2 < 3 := by
    intro k hk
    simp only [keysL, List.mem_flatMap, List.mem_range, List.mem_map] at hk
    obtain ⟨M, hM, e, he, rfl⟩ := hk
    exact ⟨hM, he⟩
  obtain ⟨T, hT, h1, h2⟩ := runKeys_spec W V hW hV menu R hR q caps i hi keysL hk _ out _
    (accPacks_zero W _ R) h
  have hr : R.getD idx 0 ∈ R := by
    rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
  have hfit : Fits W (R.map fun r => T r col jj) := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨r, hr', rfl⟩ := hx
    have := h2 r hr' col jj hj
    omega
  rw [hT.rows col hcol jj hj, pk_lane W _ hfit idx, partialRef_eq]
  have := h1 (R.getD idx 0) col jj hcol
  have e1 : (List.map (fun r => T r col jj) R).getD idx 0 = T (R.getD idx 0) col jj := by
    rw [List.getD_eq_getElem _ _ (by simpa using hidx), List.getElem_map, List.getD_eq_getElem _ _ hidx]
  rw [e1]
  omega

end Uniform2752InteriorJ3
