import Uniform2752InteriorBandSieveExtraGroup
import Uniform2752InteriorBandLevelRound
import Uniform2752InteriorBandSieveUpperRef
import Uniform2752LargeFirstReadSieveTail
import Uniform2752InteriorBandImageBound
import Uniform2752LargeFirstReadWrappedMask
import Uniform2752LargeFirstBooks
import Uniform2752InteriorBandSieveShortRef
import Mathlib
import Uniform2752LargeFirstReadExactCeil
import Uniform2752InteriorBandRequired
import Uniform2752LargeFirstPlan
import Uniform2752InteriorBandMixItem
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveUpperRef
open Uniform2752InteriorBandSieveExtraGroup (getD_zipWith_max foldl_max_le mxOf_getD)

theorem levels_width (i : ℕ) (s : Tail) :
    (levels i s).length = CUT + 1 - min i CUT := by
  have aux (f k d l a b : ℕ) (fuel : CUT ≤ i+l+f) :
      (levelsLow i k d f l a b).length = CUT - i - l + 1 := by
    induction f generalizing l a b with
    | zero => rw [levelsLow,List.length_singleton]; omega
    | succ f ih =>
      rw [levelsLow]
      split
      · dsimp only
        split
        · rw [List.length_cons,List.length_replicate]
        rw [List.length_cons,ih _ _ _ (by omega)]
        omega
      rw [List.length_singleton]
      omega
  rw [levels,aux _ _ _ _ _ _ (by omega)]
  omega

theorem menu_price {q r i m g j : ℕ} {c : ℤ} {s : Tail}
    {menu : List (ℕ × ℕ × ℤ)} (entry : (m,g,c) ∈ menu)
    (eq : small q r m c g = some s) (range : j < CUT+1-i) :
    (levels i s).getD j 0 ≤ (mxOf q r i menu).getD j 0 := by
  rw [mxOf_getD,if_pos range]
  apply ((foldl_max_le _ _ _).mp le_rfl).2
  exact List.mem_map.mpr ⟨(m,g,c),entry,by simp [terms,eq]⟩
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveUpperRef
open Uniform2752InteriorBandSieveExtraGroup (getD_zipWith_max foldl_max_le mxOf_getD)

theorem best_price {P : List (ℕ × Tail)} {low g : ℕ} {s : Tail}
    (entry : (g,s) ∈ P) (ok : low ≤ g) (i j : ℕ) (hj : j < CUT+1-min i CUT) :
    (levels i s).getD j 0 ≤ (bestAt i P low (CUT+1-min i CUT)).getD j 0 := by
  have aux (L : List (ℕ × Tail)) (acc : List ℕ) (size : acc.length = CUT+1-min i CUT) :
      let val := (L.foldl (fun a e => vmax a (levels i e.2)) acc).getD j 0
      acc.getD j 0 ≤ val ∧ ((g,s) ∈ L → (levels i s).getD j 0 ≤ val) := by
    induction L generalizing acc with
    | nil => simp
    | cons e L ih =>
      have step := ih (vmax acc (levels i e.2)) (by
        rw [vmax,List.length_zipWith,size,levels_width,min_self])
      have hit := step.1
      rw [vmax,getD_zipWith_max _ _ _ (by rw [size,levels_width]),if_pos (by omega)] at hit
      refine ⟨(max_le_iff.mp hit).1,fun mem => ?_⟩
      rcases List.mem_cons.mp mem with eq|mem
      · subst e
        exact (max_le_iff.mp hit).2
      exact step.2 mem
  exact (aux (P.filter fun e => decide (low ≤ e.1)) _ (List.length_replicate ..)).2
    (List.mem_filter.mpr ⟨entry,decide_eq_true ok⟩)
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveUpperRef
open Uniform2752InteriorBandSieveExtraGroup (getD_zipWith_max foldl_max_le mxOf_getD)

open Uniform2752InteriorBandSieveBinsRef (gapList)
open Uniform2752InteriorBandSieveShortRef (MAXM MAXG)

def longCost (caps : List ℕ) (e g : ℕ) : ℤ := 4*g - (caps.getD 0 0 / 4 : ℕ) - 4*e

theorem profile_iff {q r m e g : ℕ} {caps : List ℕ} {s : Tail} :
    (g,s) ∈ profilesFor q r caps m e ↔
      m ≤ q ∧ g ∈ gapList m e ∧ ¬ (m ≤ 5 ∧ g ≤ 36) ∧
      small q r m (longCost caps e g) g = some s := by
  rw [profilesFor]
  split
  next h => simp [not_le.mpr h]
  next h =>
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨g',hg',eq⟩
      split at eq
      · contradiction
      next long =>
        obtain ⟨s',hs',es⟩ := Option.map_eq_some_iff.mp eq
        cases es
        exact ⟨not_lt.mp h,List.mem_reverse.mp hg',long,hs'⟩
    · rintro ⟨_,hg,long,hs⟩
      refine ⟨g,List.mem_reverse.mpr hg,?_⟩
      rw [if_neg (show ¬(m ≤ MAXM ∧ g ≤ MAXG) from long)]
      exact Option.map_eq_some_iff.mpr ⟨s,hs,rfl⟩

theorem best_zero {q r m e g : ℕ} {caps : List ℕ} {s : Tail}
    (entry : (g,s) ∈ profilesFor q r caps m e) (n : ℕ) :
    bestZero (profilesFor q r caps m e) g n = levels 0 s := by
  have aux (P : List (ℕ × Tail)) (mem : (g,s) ∈ P)
      (uniq : ∀ u, (g,u) ∈ P → u = s) :
      P.find? (fun a => a.1 == g) = some (g,s) := by
    induction P with
    | nil => simp at mem
    | cons a P ih =>
      obtain ⟨l,u⟩ := a
      by_cases eq : l = g
      · subst l
        have eu := uniq u (by simp)
        simp [eu]
      have tail : (g,s) ∈ P := (List.mem_cons.mp mem).resolve_left (by simp [Ne.symm eq])
      simpa [eq] using ih tail (fun v hv => uniq v (List.mem_cons_of_mem _ hv))
  have eq := aux _ entry (by
    intro u hu
    exact Option.some.inj ((profile_iff.mp hu).2.2.2.symm.trans (profile_iff.mp entry).2.2.2))
  rw [bestZero,eq]
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveUpperRef (SCALE CUT levelsTop levelsLow levels)
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
variable {r m k N c i z a b : ℕ}

theorem top_price (f : ℕ) (cell : Cell r m k N c i z a b) (fuel : k ≤ z+f)
    (before : ∀ j, 7-i ≤ j → j < z → ratioDen N j ≤ ratioNum k i j)
    (t : ℕ) (sat : 7 ≤ i+t) :
    levelValue r m k N c i t ≤ (levelsTop i k (divisor N) f z a b : ℚ) / SCALE := by
  induction f generalizing z a b with
  | zero =>
    have stop : ratioNum k i z ≤ ratioDen N z := by
      simp [ratioNum,Nat.sub_eq_zero_of_le (show k ≤ z by omega)]
    exact cell.tail SCALE (by unfold SCALE; positivity) before stop t sat
  | succ f ih =>
    rw [levelsTop]
    by_cases live : z < k
    case neg =>
      rw [if_neg live]
      have stop : ratioNum k i z ≤ ratioDen N z := by
        simp [ratioNum,Nat.sub_eq_zero_of_le (not_lt.mp live)]
      exact cell.tail SCALE (by unfold SCALE; positivity) before stop t sat
    rw [if_pos live]
    dsimp only
    split
    next stop => exact cell.tail SCALE (by unfold SCALE; positivity) before stop t sat
    next go =>
      refine ih cell.step (by omega) ?_
      intro j hj lt
      rcases Nat.lt_or_eq_of_le (show j ≤ z by omega) with h|h
      · exact before j hj h
      subst j
      exact le_of_not_ge go
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveUpperRef (SCALE CUT levelsTop levelsLow levels)
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
variable {r m k N c i z a b : ℕ}

theorem low_price (f : ℕ) (cell : Cell r m k N c i z a b) (fuel : 7-i ≤ z+f)
    (start : z ≤ 7-i) (t : ℕ) (lo : z ≤ t) (hi : t ≤ k) :
    levelValue r m k N c i t ≤
      ((levelsLow i k (divisor N) f z a b).getD (min t (7-i)-z) 0 : ℚ) / SCALE := by
  induction f generalizing z a b with
  | zero =>
    rw [levelsLow,show min t (7-i)-z = 0 by omega]
    exact top_price k cell (by omega) (by intros; omega) t (by omega)
  | succ f ih =>
    rw [levelsLow]
    by_cases live : i+z < CUT
    case neg =>
      rw [if_neg live]
      unfold CUT at live
      rw [show min t (7-i)-z = 0 by omega]
      exact top_price k cell (by omega) (by intros; omega) t (by omega)
    rw [if_pos live]
    dsimp only
    unfold CUT at live
    by_cases now : t = z
    · subst t
      rw [show min z (7-i)-z = 0 by omega]
      split <;> exact cell.round SCALE (by unfold SCALE; positivity)
    rw [if_neg (show ¬ k < z+1 by omega),
      show min t (7-i)-z = min t (7-i)-(z+1)+1 by omega,
      show k+1-(z+1) = k-z by omega]
    exact ih cell.step (by omega) (by omega) (by omega)
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveUpperRef (SCALE CUT levelsTop levelsLow levels)
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
variable {r m k N c i z a b : ℕ}

open Uniform2752InteriorBandSieveUpperRef (falling)

theorem falling_eq (R n : ℕ) : Uniform2752InteriorBandSieveUpperRef.falling R n = fallNat R n := by
  induction n with
  | zero => simp [fallNat]; rfl
  | succ n ih =>
    change Uniform2752InteriorBandSieveUpperRef.falling R n * (R-n) = _
    rw [ih,fallNat,fallNat,prod_range_succ]

theorem tail_price (R m g k i t : ℕ) (c : ℤ) (legal : ∀ j < k, 8*j < c.toNat)
    (hi : t ≤ k) :
    levelValue R m k (4*g) c.toNat i t ≤
      ((levels i (tailAt R m g c k)).getD (min 7 (i+t) - min 7 i) 0 : ℚ) / SCALE := by
  have h := low_price CUT (init_cell (R := R) (m := m) (N := 4*g) (i := i) legal)
    (by unfold CUT; omega) (Nat.zero_le _) t (Nat.zero_le _) hi
  unfold levels tailAt
  rw [falling_eq,show min 7 (i+t) - min 7 i = min t (7-i)-0 by omega]
  exact h
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

theorem gap_interval (xs : List Arc) (v n : ℕ) (loV : v ≤ n) (hiN : n < 128)
    (valid : ∀ x ∈ xs, x ∈ arcs) (outside : ∀ x ∈ xs, n ∉ cells x) :
    ∃ iv ∈ intervals v (xs.map index), iv.1 ≤ n ∧ n < iv.2 := by
  induction xs generalizing v with
  | nil =>
    have lt : v < Uniform2752InteriorBandSieveRef.width := loV.trans_lt hiN
    rw [List.map_nil,intervals,if_pos lt]
    exact ⟨_,List.mem_singleton_self _,loV,hiN⟩
  | cons x xs ih =>
    have good := valid x (by simp)
    simp only [List.map_cons,intervals,Uniform2752InteriorBandSieveRef.lo,
      Uniform2752InteriorBandSieveRef.hi,at_index good,record]
    by_cases left : n < lo x
    · refine ⟨(v,lo x),List.mem_append_left _ ?_,loV,left⟩
      rw [if_pos (loV.trans_lt left)]
      exact List.mem_singleton_self _
    have next : hi x ≤ n := by
      by_contra! no
      exact outside x (by simp) (mem_Ico.mpr ⟨le_of_not_gt left,no⟩)
    obtain ⟨iv,mem,low,high⟩ := ih _ next (fun y hy => valid y (List.mem_cons_of_mem _ hy))
      (fun y hy => outside y (List.mem_cons_of_mem _ hy))
    exact ⟨iv,List.mem_append_right _ mem,low,high⟩

theorem gap_covered {S : Finset Arc} (valid : Profile.Valid S) {z : ℤ} (hz : z ∈ gaps S) :
    ∃ iv ∈ intervals 0 (encoded S), iv.1 ≤ z.toNat/4 ∧ z.toNat/4 < iv.2 := by
  have en := valid.1.enumerated valid.2.1 valid.2.2
  obtain ⟨h,no⟩ := mem_filter.mp hz
  have bound := mem_Ico.mp h
  exact gap_interval _ _ _ (Nat.zero_le _) (by omega) en.valid
    fun x hx mem => no (mem_biUnion.mpr ⟨x,mem_ordered.mp hx,mem⟩)
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

theorem mask_exact {S : Finset Arc} (valid : Profile.Valid S) (h : ℕ) :
    let m := imageMask h (intervals 0 (encoded S)) 0
    ((range (RES+1)).filter (fun i => m.testBit i = true)).image (fun i : ℕ => (i : ℤ)) =
      resid h (gaps S) := by
  intro m
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact bit_mem valid _ _ (mem_filter.mp hi).2
  intro hx
  obtain ⟨⟨z,t⟩,mem,rfl⟩ := mem_image.mp hx
  obtain ⟨hz,ht⟩ := mem_product.mp mem
  have nonneg : 0 ≤ z := (mem_Ico.mp (mem_filter.mp hz).1).1
  let i := (2^h*z.toNat+t)%2049
  have lt : i < RES := Nat.mod_lt _ (by decide)
  have hit : m.testBit i = true := mask_cell (mem_range.mp ht) (gap_covered valid hz)
  refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega : i < RES+1),hit⟩,?_⟩
  change (i : ℤ) = (2^h*z+(t : ℤ))%2049
  simp [i,Int.toNat_of_nonneg nonneg]

theorem images_exact {S : Finset Arc} (valid : Profile.Valid S) {k : ℕ} (hk : k < 5) :
    (images (intervals 0 (encoded S))).getD k 0 = (resid (k+2) (gaps S)).card := by
  rw [images,List.getD,List.getElem?_eq_getElem (by simpa using hk),Option.getD_some,
    List.getElem_map,List.getElem_range,popc_eq]
  have eq := mask_exact valid (k+2)
  dsimp only at eq
  rw [← eq]
  symm
  apply card_image_of_injective
  exact Int.ofNat_injective
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf)
open Small.FirstBooks

def bookCaps : ℕ → List ℕ
  | 29 => [289,405,637,1101,2029]
  | 30 => [303,423,663,1143,2103]
  | 31 => [316,440,688,1184,2176]
  | 32 => [330,458,714,1226,2250]
  | 33 => [343,475,739,1267,2323]
  | 34 => [358,494,765,1308,2396]
  | 35 => [372,512,791,1351,2471]
  | 36 => [386,530,818,1394,2546]
  | 37 => [401,549,845,1437,2621]
  | 38 => [417,569,872,1480,2696]
  | 39 => [433,589,901,1524,2771]
  | 40 => [448,608,928,1568,2847]
  | 41 => [465,628,956,1612,2923]
  | 42 => [482,650,986,1657,3001]
  | 43 => [499,671,1015,1702,3077]
  | 44 => [518,694,1045,1748,3155]
  | 45 => [536,716,1075,1794,3233]
  | _ => []

theorem book_caps (q : ℕ) (lo : 29 ≤ q) (hi : q ≤ 45) :
    capsOf q (FirstBooks.K q) = bookCaps q := by
  interval_cases q <;> decide +kernel

theorem book_cap (q : ℕ) (lo : 29 ≤ q) (hi : q ≤ 45) (k : ℕ) (hk : k < 5) :
    (capsOf q (FirstBooks.K q)).getD k 0 = C q (k+2) := by
  rw [book_caps q lo hi]
  interval_cases q <;> interval_cases k <;> rfl

theorem book29_caps : capsOf 29 Q29.K = [289,405,637,1101,2029] :=
  book_caps 29 le_rfl (by decide)

theorem book29_cap (k : ℕ) (hk : k < 5) :
    (capsOf 29 Q29.K).getD k 0 = C 29 (k+2) :=
  book_cap 29 le_rfl (by decide) k hk
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf)
open Small.FirstBooks
open Reentry.LargePort.FirstCover

theorem needQ (q : ℕ) (lo : 29 ≤ q) (hi : q ≤ 45) {S : Finset Arc} (valid : Profile.Valid S) :
    (need (capsOf q (FirstBooks.K q)) S).toNat =
      Small.windowDemand (C q) S - 4 * Small.eta (gaps S) := by
  have ends : Small.eta (gaps S) = Uniform2752InteriorBandSieveBinsRef.eta
      (Profile.profile S).a (Profile.profile S).z := Profile.ends valid.2.1
  rw [ends]
  exact mandatory_exact _ _ (C q) (fun h => (resid h (gaps S)).card) _
    (book_cap q lo hi) (fun _ hk => images_exact valid hk)

theorem requiredQ (q : ℕ) (lo : 29 ≤ q) (hi : q ≤ 45) {xs : List Arc}
    (valid : Profile.Valid xs.toFinset) (nodup : xs.Nodup) :
    requiredCells q xs = Small.FirstLists.required (FirstBooks.K q) q xs.toFinset := by
  have eq : (gaps xs.toFinset).card = (missing xs.toFinset).card * 4 := depth_nine _
  have size : xs.toFinset.card = xs.length := List.toFinset_card_of_nodup nodup
  have short : (gaps xs.toFinset).card ≤ 144 ↔ (missing xs.toFinset).card ≤ 36 := by omega
  unfold requiredCells Small.FirstLists.required
  dsimp only
  simp only [size,short,needQ q lo hi valid,book_cap q lo hi 0 (by decide)]
  split
  · rfl
  rw [eq,Nat.mul_comm _ 4]

theorem need29 {S : Finset Arc} (valid : Profile.Valid S) :
    (need (capsOf 29 Q29.K) S).toNat =
      Small.windowDemand (C 29) S - 4 * Small.eta (gaps S) :=
  needQ 29 le_rfl (by decide) valid

theorem required29 {xs : List Arc} (valid : Profile.Valid xs.toFinset)
    (nodup : xs.Nodup) :
    requiredCells 29 xs = Small.FirstLists.required Q29.K 29 xs.toFinset :=
  requiredQ 29 le_rfl (by decide) valid nodup
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Small.FirstBooks
open Reentry.LargePort.FirstCover
open Uniform2752InteriorBandSieveShortRef (capsOf)
open Uniform2752InteriorBandSieveUpperRef (small levels SCALE)

def signedCost (q : ℕ) (S : Finset Arc) : ℤ :=
  if S.card ≤ 5 ∧ (missing S).card ≤ 36 then need (capsOf q (FirstBooks.K q)) S
  else longCost (capsOf q (FirstBooks.K q)) (Small.eta (gaps S)) (missing S).card

theorem signed_eq (q : ℕ) (S : Finset Arc) :
    (signedCost q S).toNat = Small.FirstLists.required (FirstBooks.K q) q S := by
  unfold signedCost Small.FirstLists.required
  split
  · rfl
  unfold longCost
  omega

variable {q : ℕ} {xs : List Arc} {r : ℕ}

theorem physical_tail (lo : 29 ≤ q) (hi : q ≤ 45) (valid : Profile.Valid xs.toFinset)
    (nodup : xs.Nodup) (live : xs.length + (firstPlan q r).len xs ≤ q) :
    let S := xs.toFinset
    let c := signedCost q S
    let g := (missing S).card
    small q r S.card c g = some (tailAt r S.card g c ((firstPlan q r).len xs)) := by
  have size : xs.toFinset.card = xs.length := List.toFinset_card_of_nodup nodup
  have eq : (gaps xs.toFinset).card = 4 * (missing xs.toFinset).card := by
    rw [Nat.mul_comm]; exact depth_nine _
  have cost := (requiredQ q lo hi valid nodup).trans (signed_eq q _).symm
  dsimp only
  change xs.length + takeCount q r xs.length (gaps xs.toFinset).card (requiredCells q xs) ≤ q at live
  rw [cost,eq] at live
  have fit : (signedCost q xs.toFinset).toNat ≤ 8*(q-xs.length) := by
    by_contra! excess
    rw [takeCount,if_pos excess] at live
    omega
  rw [size,small_eq (by omega) fit]
  simp only [firstPlan,eq,cost]

theorem physical_level (lo : 29 ≤ q) (hi : q ≤ 45) (valid : Profile.Valid xs.toFinset)
    (nodup : xs.Nodup) (i t : ℕ) (ht : t ≤ (firstPlan q r).len xs) :
    let S := xs.toFinset
    let c := signedCost q S
    let k := (firstPlan q r).len xs
    Small.levelValue r xs.length k (gaps S).card (requiredCells q xs) i t ≤
      ((levels i (tailAt r S.card (missing S).card c k)).getD
        (min 7 (i+t) - min 7 i) 0 : ℚ) / SCALE := by
  have eq : (gaps xs.toFinset).card = 4 * (missing xs.toFinset).card := by
    rw [Nat.mul_comm]; exact depth_nine _
  have cost := (requiredQ q lo hi valid nodup).trans (signed_eq q _).symm
  have ok : ∀ j < (firstPlan q r).len xs, 8*j < (signedCost q xs.toFinset).toNat := by
    intro j hj
    rw [← cost]
    have h : (firstPlan q r).len xs = 0 ∨
        8*((firstPlan q r).len xs-1) < requiredCells q xs := take_legal _ _ _ _ _
    omega
  dsimp only
  rw [List.toFinset_card_of_nodup nodup,eq,cost]
  exact tail_price _ _ _ _ _ _ _ ok ht
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

def shortCell (q r i h : ℕ) (k : BinKey) : ℕ :=
  (mxOf q r i (menuOf (capsOf q (FirstBooks.K q)) k)).getD (h-i) 0

def bestCell (i h l : ℕ) (P : List (ℕ × Tail)) : ℕ :=
  let n := CUT+1-min i CUT
  (if i = 0 then bestZero P l n else bestAt i P l n).getD (h-min i CUT) 0

def longCell (q r i h m e l : ℕ) : ℕ :=
  let P := profilesFor q r (capsOf q (FirstBooks.K q)) m e
  if P.isEmpty then 0 else bestCell i h l P

def columnPrices (q r col h i : ℕ) : Prices (min q 33) i where
  short k := if k.2.2.2.1 = col ∧ i ≤ 5 ∧ i ≤ h then
    (k.2.2.2.2 : ℚ) / 91 * ((shortCell q r i h k : ℚ) / SCALE / 26^i) else 0
  long k l := if k.2.2 = col ∧ min i CUT ≤ h ∧ l ≤ maxGap k.1 k.2.1 then
    (longCell q r i h k.1 k.2.1 l : ℚ) / SCALE / 26^i else 0
  short_nn := by intros; split <;> positivity
  long_nn := by intros; split <;> positivity
  stop := by
    intro k _ l past
    exact if_neg (fun hit => past.not_ge hit.2.2)
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
