import Uniform2752InteriorJ3KeyRef
import Uniform2752InteriorBandSieveBinsLookup

/-! One key against `partialRef` (InteriorLoadBound2752 section 5.1). For a key
`(M, eta)` and a column `col < 21`, the reference inner sum over the 129 lows of
`best[j] * bins` is at most the sum over the key's bins rows of the running
maximum at the row's low times the row's column weight, which is what the packed
sweep adds (`sweepK_spec`, `sweepKZ_spec`). -/

namespace Uniform2752InteriorJ3
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveRef
open Uniform2752InteriorBandSievePacked Uniform2752InteriorBandSieveBinsTab
open Uniform2752InteriorBandSieveBinsLookup

theorem packs_zero (W V n : Nat) (R : List Nat) :
    Packs W V n R (List.replicate n 0) fun _ => List.replicate n 0 := by
  have z : ∀ jj, (List.replicate n 0).getD jj 0 = 0 := fun jj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  refine ⟨by simp, fun _ _ => by simp, fun jj _ => ?_, fun _ _ jj _ => ?_⟩
  · rw [z, pk_zeros]; intro x hx; simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl
  · rw [z]; exact Nat.two_pow_pos _

/-- The packed sweep of one key, from the lows below 129. -/
def sweepK (W NL n : Nat) (rows : List (Nat × List (Nat × Nat))) (full : List (Nat × List Nat))
    (acc : List (List Nat)) : List (List Nat) :=
  sweepP W NL rows (full.dropWhile fun e => decide (129 ≤ e.1))
    (absorbP W NL (List.replicate n 0) (full.takeWhile fun e => decide (129 ≤ e.1))) acc

theorem sweepK_spec (W V n C : Nat) (hW : 1 < W) (hV : V + 1 ≤ W) (R : List Nat)
    (LV : Nat → Nat → List Nat) (full : List (Nat × List Nat))
    (hdesc : full.Pairwise fun a b => b.1 < a.1)
    (hfull : ∀ e ∈ full, Packs W V n R e.2 fun r => LV r e.1)
    (rows : List (Nat × List (Nat × Nat))) (hrows : DescRows 129 rows)
    (acc : List (List Nat)) (S : Nat → Nat → Nat → Nat) (hA : AccPacks W n C R acc S) :
    AccPacks W n C R (sweepK W R.length n rows full acc)
      fun r col jj => S r col jj + (rows.map fun x => (refB n LV full r x.1).getD jj 0 * cntSum col x.2).sum := by
  have h0 := absorb_spec W V n hW hV R LV (full.takeWhile fun e => decide (129 ≤ e.1)) _ _ (packs_zero W V n R)
    fun e he => hfull e ((List.takeWhile_prefix _).subset he)
  have eq : (fun r => ((full.takeWhile fun e => decide (129 ≤ e.1)).map (·.1)).foldl
      (fun acc g => vmax acc (LV r g)) (List.replicate n 0)) = fun r => refB n LV full r 129 := by
    funext r; unfold refB; rw [filter_eq_takeWhile (·.1) 129 full hdesc]
  rw [eq] at h0
  exact sweep_spec W V n C hW hV R LV full hdesc hfull rows 129 _ acc S hrows h0 hA

theorem look_le_cntSum (col : Nat) : ∀ ser : List (Nat × Nat), look col ser ≤ cntSum col ser := by
  intro ser
  induction ser with
  | nil => exact Nat.le_refl _
  | cons x ser ih =>
    obtain ⟨c, cnt⟩ := x
    rw [cntSum_cons]
    unfold look
    split_ifs with e
    · omega
    · omega

theorem descRows_of (rows : List (Nat × List (Nat × Nat))) (col B : Nat)
    (h : Desc B (colRow rows col) = true) : DescRows B rows := by
  unfold DescRows
  induction rows generalizing B with
  | nil => rfl
  | cons x rows ih =>
    simp only [colRow, List.map_cons, Desc, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih x.1 h.2⟩

theorem sum_map_le {α : Type} (f g : α → Nat) : ∀ l : List α, (∀ x ∈ l, f x ≤ g x) →
    (l.map f).sum ≤ (l.map g).sum := by
  intro l
  induction l with
  | nil => intro _; exact Nat.le_refl _
  | cons a l ih =>
    intro h
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- The reference inner sum of one key, by its bins rows. -/
theorem key_le (f : Nat → Nat) (rows : List (Nat × List (Nat × Nat))) (col : Nat)
    (h : Desc 129 (colRow rows col) = true) :
    ((List.range 129).map fun low => f low * look low (colRow rows col)).sum ≤
      (rows.map fun x => f x.1 * cntSum col x.2).sum := by
  rw [sum_look f 129 _ h]
  unfold colRow
  rw [List.map_map]
  apply sum_map_le
  intro x _
  exact Nat.mul_le_mul_left _ (look_le_cntSum col x.2)

theorem bins_look (i M eta' low col : Nat) (hi : i < 34) (hM : M < 34) (heta : eta' < 3) (hcol : col < 21)
    (hlow : low < 129) : bins i M eta' low col = look low (colRow (keyRows (binsD i) M eta') col) := by
  rw [bins_eq]; unfold binsFast; rw [if_pos ⟨hi, hM, heta, hcol, hlow⟩]; rfl

/-- The reference inner sum of key `(M, eta)` at rate `r`, for `i > 0`. -/
theorem inner_le (q r : Nat) (caps : List Nat) (i M eta' j col : Nat) (hi0 : 0 < i) (hi : i < 34) (hM : M < 34)
    (heta : eta' < 3) (hcol : col < 21) (full : List (Nat × List Nat))
    (hf : full.map (·.1) = keyGaps q (caps.getD 0 0) M eta') :
    ((List.range 129).map fun low =>
      (if i = 0 then bestZero (profilesFor q r caps M eta') low (CUT + 1 - min i CUT)
        else bestAt i (profilesFor q r caps M eta') low (CUT + 1 - min i CUT)).getD j 0 * bins i M eta' low col).sum ≤
    ((keyRows (binsD i) M eta').map fun x =>
      (refB (CUT + 1 - min i CUT) (keyLV q (caps.getD 0 0) i M eta') full r x.1).getD j 0 * cntSum col x.2).sum := by
  have hd := (good_spec i (binsD i) (binsD_good i hi) M eta' col hM heta hcol).1
  have e : ∀ low ∈ List.range 129,
      (if i = 0 then bestZero (profilesFor q r caps M eta') low (CUT + 1 - min i CUT)
        else bestAt i (profilesFor q r caps M eta') low (CUT + 1 - min i CUT)).getD j 0 * bins i M eta' low col =
      (refB (CUT + 1 - min i CUT) (keyLV q (caps.getD 0 0) i M eta') full r low).getD j 0 *
        look low (colRow (keyRows (binsD i) M eta') col) := by
    intro low hl
    rw [if_neg (by omega), bestAt_eq q r caps i M eta' low full hf,
      bins_look i M eta' low col hi hM heta hcol (List.mem_range.mp hl)]
  rw [List.map_congr_left e]
  exact key_le (fun low => (refB _ _ full r low).getD j 0) _ col hd

/-- The `i = 0` form. -/
theorem inner_le_zero (q r : Nat) (caps : List Nat) (M eta' j col : Nat) (hM : M < 34)
    (heta : eta' < 3) (hcol : col < 21) (full : List (Nat × List Nat))
    (hf : full.map (·.1) = keyGaps q (caps.getD 0 0) M eta') :
    ((List.range 129).map fun low =>
      (if (0 : Nat) = 0 then bestZero (profilesFor q r caps M eta') low (CUT + 1 - min 0 CUT)
        else bestAt 0 (profilesFor q r caps M eta') low (CUT + 1 - min 0 CUT)).getD j 0 * bins 0 M eta' low col).sum ≤
    ((keyRows (binsD 0) M eta').map fun x =>
      (refZ (CUT + 1 - min 0 CUT) (keyLV q (caps.getD 0 0) 0 M eta') full r x.1).getD j 0 * cntSum col x.2).sum := by
  have hd := (good_spec 0 (binsD 0) (binsD_good 0 (by decide)) M eta' col hM heta hcol).1
  have e : ∀ low ∈ List.range 129,
      (if (0 : Nat) = 0 then bestZero (profilesFor q r caps M eta') low (CUT + 1 - min 0 CUT)
        else bestAt 0 (profilesFor q r caps M eta') low (CUT + 1 - min 0 CUT)).getD j 0 * bins 0 M eta' low col =
      (refZ (CUT + 1 - min 0 CUT) (keyLV q (caps.getD 0 0) 0 M eta') full r low).getD j 0 *
        look low (colRow (keyRows (binsD 0) M eta') col) := by
    intro low hl
    rw [if_pos rfl, bestZero_eq q r caps M eta' low full hf,
      bins_look 0 M eta' low col (by decide) hM heta hcol (List.mem_range.mp hl)]
  rw [List.map_congr_left e]
  exact key_le (fun low => (refZ _ _ full r low).getD j 0) _ col hd

end Uniform2752InteriorJ3
