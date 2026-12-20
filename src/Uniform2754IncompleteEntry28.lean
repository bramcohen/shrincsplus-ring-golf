import Uniform2754IncompleteTop32
import Uniform2754IncompleteCollapseTop
import Uniform2754IncompleteEntry28G0
import Uniform2754IncompleteEntry28G1
import Uniform2754IncompleteEntry28G2
/-!
The entry of the Incomplete suffix fold at load 28, as a table (judeallred-f1, CH40b).

`E28` (`IncompleteEntry28Data`) is a stated table by the two entry degrees `I` (names of the latest
word, with its centers) and `J` (older names), `I, J < 30`, in numerators over `2^120`.

* `collapsed28_le`: the collapsed cut-28 block (`IncompleteCollapse.collapsed` of
  `IncompleteLaw.block28` at capacity 29 with the slot polynomials at load 28) on the stored cut-32
  vector `IncompleteTop32.Top32` is at most `Σ_{I, J} w I J · E28[I][J] / 2^120`, for every entry
  weight `w`.
* `entry28_le`: so is the entry of the exact two-block fold `[32, 28]` from the seed, by
  `IncompleteTop32.reach32` and `IncompleteCollapse.entry_fold_le`.  The cut-28 vector is never
  stored.

**Named inputs** of `entry28_le`, as for `reach32`: `virt` with the seed bound `hv` against the
stated table `IncompleteTop32Data.Vs`, and `capf` with `IncompleteSlotRoots.CapOk capf`.
`collapsed28_le` needs `CapOk capf` only.

Everything else is proved: the split of the collapsed block into one seed step per slice of the
stored vector (`IncompleteCollapseTop.collapsed_two_le`), each seed step by the same lemmas as the
cut-32 step (`IncompleteTop32.group_le`), the word table by `IncompleteWordsBlock.block28_word` and
the summed rounding of `IncompleteWordSum28`, the slot polynomials by the six mask modules of cut 28,
and the tables by the kernel checks of `IncompleteEntry28Data` and `IncompleteEntry28G{0,1,2}`.
-/
namespace Uniform2754.IncompleteEntry28

open Finset BlockFold IncompleteBlockFold IncompleteSlots IncompleteCells IncompletePoly2
  IncompleteWordEval IncompleteMaskEval IncompleteMaskData IncompleteTopEval IncompleteSeedStep
  IncompleteLaw IncompleteWordInt IncompleteWordCert IncompleteCollapse IncompleteCollapseTop
  IncompleteEntryEval IncompleteTop32 IncompleteTop32Data IncompleteEntry28Data

/-- Every monomial of `monsOf` has its early names among its secondary names. -/
theorem monsOf_e_le (P : SPoly) (cap a : ℕ) (v : Mon) (hv : v ∈ monsOf P cap a) : v.e ≤ v.j := by
  unfold monsOf at hv
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range] at hv
  obtain ⟨j, _, l, _, e, he, h⟩ := hv
  by_cases h0 : P j l e = 0
  · simp [h0] at h
  · simp only [h0, if_false, Option.some.injEq] at h
    rw [← h]
    show e ≤ j
    omega

theorem wq_zero (Wk : Bool → List (List (List ℕ))) (good : Bool) (a m i : ℕ) :
    wq 0 Wk good a m i = List.getD (List.getD (List.getD (Wk good) a []) m []) i 0 := by
  unfold wq
  simp

/-- The summed and rounded word tables by good flag. -/
noncomputable def Wk28 : Bool → List (List (List ℕ)) := fun good => List.getD IncompleteWordSum28.Ws good.toNat []

/-- The rounded table against the summed word table of the cut-28 block. -/
theorem word28 (gs : List Group) (good : Bool) (a m i : ℕ) (ha : a ≤ 29) (hm : m < 16) (hi : i ≤ a) :
    (sumBlock (block28 29 gs)).word good m 0 (a - 0) i ≤ (wq 0 Wk28 good a m i : ℚ≥0) / 2 ^ FW
      ∧ wq 0 Wk28 good a m i < 2 ^ BW := by
  obtain ⟨h1, h2⟩ := IncompleteWordSum.wsChk_spec spec28 (2 ^ 540) 112 118 IncompleteWords28.W good a _
    (IncompleteWordSum28.ws_all good a (by omega)) m hm i hi
  rw [sumBlock_word, wq_zero, FW_eq, BW_eq,
    sum_congr rfl fun k hk => by
      rw [IncompleteWordsBlock.block28_word 29 gs good m k (a - k) i hm (by rw [mem_range] at hk; omega)]]
  exact ⟨IncompleteWordSum.ws_le spec28 (by decide) _ _ _ _ _ _ _ _ h1, h2⟩

theorem ret28 (gs : List Group) : (sumBlock (block28 29 gs)).ret = ((4 : ℕ) : ℚ≥0) / 2 ^ 11 := by
  show (2⁻¹ : ℚ≥0) ^ 9 = ((4 : ℕ) : ℚ≥0) / 2 ^ 11
  rw [inv_pow, eq_div_iff (by positivity), inv_mul_eq_div, div_eq_iff (by positivity)]
  norm_num

/-- The stored cut-32 vector by its three coordinates. -/
noncomputable def tv32 (k a u : ℕ) : ℚ≥0 := (topNum TP k a u : ℚ≥0) / 2 ^ FT

theorem top32_two : Top32 = two tv32 := by
  funext s
  unfold Top32 two tv32 IncompleteTop32.row topNum
  rfl

/-- The slice `x` of the stored vector, at the scale `1/256`. -/
noncomputable def vx (x i h : ℕ) : ℚ≥0 := if i + x + h ≤ 29 then (topNum TP i x h : ℚ≥0) / 2 ^ FT / 256 else 0

theorem tv32_vx (x i h : ℕ) (hih : i + x + h ≤ 29) : tv32 i x h = 256 * vx x i h := by
  unfold vx tv32
  rw [if_pos hih, mul_div_cancel₀ _ (by norm_num)]

theorem vx_le (x : ℕ) (hx : x < 30) (i h : ℕ) (_ : i + h ≤ 29) :
    vx x i h * (h.factorial : ℚ≥0) ≤ (look (List.getD Vx x []) i h : ℚ≥0) * 2 ^ (11 * h) / 2 ^ FV := by
  have hp := pre_all x hx
  rw [Bool.and_eq_true] at hp
  unfold vx
  split_ifs with hc
  · exact vxChk_spec TP x _ hp.1 i h hc
  · rw [zero_mul]; exact zero_le

/-- The slot polynomials of a penalty at cut 28, load 28. -/
noncomputable def P28 (capf : ℕ → ℕ → ℕ → ℕ) (pen : ℚ≥0) : Bool → ℕ → ℕ → SPoly := fun good m a =>
  maskPoly (fun i p => slot capf pen good (i + 1) (28 + i + 1) 28 p) (slotsOf m) a

theorem groupOf_eq28 (capf : ℕ → ℕ → ℕ → ℕ) (lo hi : ℕ) (hhi : hi ≤ 29) (pen : ℚ≥0) :
    groupOf capf 28 28 29 lo hi pen = grp lo hi (P28 capf pen) := by
  unfold groupOf grp P28
  rw [Nat.min_eq_right hhi]

section Group

variable (gs : List Group) (lo hi : ℕ) (hhi : hi ≤ 29) (P : Bool → ℕ → ℕ → SPoly) (MTf MTt : List (List P2))
  (g : ℕ)
  (hbf : ∀ a ≤ 29, ∀ m < 16, Bnd (tabAt MTf a m) (P false m a) (29 - a)
    ∧ cellsOk (hm W Bb 30) (tabAt MTf a m) = true)
  (hbt : ∀ a ≤ 29, ∀ m < 16, Bnd (tabAt MTt a m) (P true m a) (29 - a)
    ∧ cellsOk (hm W Bb 30) (tabAt MTt a m) = true)
  (hpa : ∀ x < 30, pnaDef 4 lo hi (List.getD Vx x []) = List.getD (List.getD PA5 x []) g []
    ∧ paOk (List.getD (List.getD PA5 x []) g []) = true)
  (hws : wsDef hi = List.getD WS g [])
  (htop : ∀ x < 30, topChk 0 MTf MTt (List.getD IncompleteWordSum28.Ws 0 []) (List.getD IncompleteWordSum28.Ws 1 [])
    (List.getD (List.getD PA5 x []) g []) (List.getD WS g []) (List.getD (List.getD TP5 x []) g []) = true)

include hhi hbf hbt hpa hws htop in
/-- One penalty group of the summed cut-28 block on one slice is below its stored row. -/
theorem group28 (x I U : ℕ) (hx : x < 30) :
    groupValue (sumBlock (block28 29 gs)) (grp lo hi P) (seed (vx x)) ⟨0, I, U, 0, 0⟩
      ≤ (dg WY (List.getD (List.getD (List.getD TP5 x []) g []) I 0) U : ℚ≥0) / 2 ^ FT := by
  have hp := pre_all x hx
  rw [Bool.and_eq_true] at hp
  have := group_le (sumBlock (block28 29 gs)) rfl 4 (by omega) (ret28 gs) rfl lo hi hhi P (vx x)
    (List.getD Vx x []) (paChk_spec _ _ hp.2).1 (vx_le x hx) MTf MTt ⟨0, I, U, 0, 0⟩ Wk28
    (List.getD (List.getD PA5 x []) g []) (List.getD WS g []) (List.getD (List.getD TP5 x []) g [])
    (fun good a m i _ ha hm hi => word28 gs good a m i ha hm hi) hbf hbt (hpa x hx).1 (hpa x hx).2 hws
    (fun _ => htop x hx)
  rw [if_pos ⟨rfl, rfl⟩] at this
  exact this

include hhi hbf hbt hpa hws htop in
/-- The weighted sum of the seed steps of one group, by the stored rows. -/
theorem group28_sum (w : ℕ → ℕ → ℚ≥0) :
    ∑ t ∈ range 30 ×ˢ range 30 ×ˢ range 30,
        cw w 256 t * groupValue (sumBlock (block28 29 gs)) (grp lo hi P) (seed (vx t.1)) ⟨0, t.2.1, t.2.2, 0, 0⟩
      ≤ ∑ t ∈ range 30 ×ˢ range 30 ×ˢ range 30,
          cw w 256 t * ((dg WY (List.getD (List.getD (List.getD TP5 t.1 []) g []) t.2.1 0) t.2.2 : ℚ≥0) / 2 ^ FT) := by
  refine sum_le_sum fun t ht => mul_le_mul' le_rfl ?_
  rw [mem_product] at ht
  exact group28 gs lo hi hhi P MTf MTt g hbf hbt hpa hws htop t.1 t.2.1 t.2.2 (mem_range.mp ht.1)

end Group

/-- The entry table against the stored rows, in fractions. -/
theorem e28_le (I J : ℕ) (hI : I < 30) (hJ : J < 30) :
    ∑ x ∈ range 30, (if x ≤ J ∧ I + J ≤ 29 then 256 * ((rowNum (List.getD TP5 x []) I (J - x) : ℚ≥0) / 2 ^ FT) else 0)
      ≤ (look E28 I J : ℚ≥0) / 2 ^ 120 := by
  have hE := eChk_spec TP5 E28 e_ok I J hI hJ
  calc ∑ x ∈ range 30, (if x ≤ J ∧ I + J ≤ 29 then 256 * ((rowNum (List.getD TP5 x []) I (J - x) : ℚ≥0) / 2 ^ FT) else 0)
      = ((∑ x ∈ range 30, (if x ≤ J ∧ I + J ≤ 29 then rowNum (List.getD TP5 x []) I (J - x) else 0) : ℕ) : ℚ≥0)
          * (256 / 2 ^ FT) := by
        push_cast
        rw [sum_mul]
        refine sum_congr rfl fun x _ => ?_
        split_ifs
        · simp only [div_eq_mul_inv]; ring
        · rw [zero_mul]
    _ ≤ (look E28 I J : ℚ≥0) * (256 / 2 ^ FT) := mul_le_mul' (by exact_mod_cast hE) le_rfl
    _ = _ := by
        rw [FT_eq, ← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
        ring

section Entry

variable (capf : ℕ → ℕ → ℕ → ℕ) (hc : IncompleteSlotRoots.CapOk capf)

include hc in
/-- **The collapsed cut-28 block on the stored cut-32 vector**, for every entry weight. -/
theorem collapsed28_le (w : ℕ → ℕ → ℚ≥0) :
    collapsed (block28 29 (groups capf 28 28 29)) w Top32
      ≤ ∑ I ∈ range 30, ∑ J ∈ range 30, w I J * ((look E28 I J : ℚ≥0) / 2 ^ 120) := by
  have hmon : ∀ g ∈ (block28 29 (groups capf 28 28 29)).groups, ∀ good m a, ∀ v ∈ g.mons good m a, v.e ≤ v.j := by
    intro g hg good m a v hv
    have hg' : g ∈ [groupOf capf 28 28 29 0 5 3, groupOf capf 28 28 29 6 12 8, groupOf capf 28 28 29 13 29 15] := hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
    rcases hg' with rfl | rfl | rfl <;> exact monsOf_e_le _ _ _ v hv
  rw [top32_two]
  refine (collapsed_two_le _ rfl w tv32 256 vx tv32_vx hmon).trans ?_
  show (List.map _ [groupOf capf 28 28 29 0 5 3, groupOf capf 28 28 29 6 12 8, groupOf capf 28 28 29 13 29 15]).sum
    ≤ _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [groupOf_eq28 capf 0 5 (by omega), groupOf_eq28 capf 6 12 (by omega), groupOf_eq28 capf 13 29 (by omega)]
  have hpre : ∀ x < 30, paChk (List.getD Vx x []) (List.getD PA5 x []) = true := fun x hx => by
    have hp := pre_all x hx
    rw [Bool.and_eq_true] at hp
    exact hp.2
  have g0 := group28_sum (groups capf 28 28 29) 0 5 (by omega) (P28 capf 3)
    IncompleteMaskB28P3G0.MT IncompleteMaskB28P3G1.MT 0
    (fun a ha m hm => by
      have := IncompleteMaskB28P3G0.bnd capf hc a ha m hm
      simp only [Nat.cast_ofNat] at this
      exact this)
    (fun a ha m hm => by
      have := IncompleteMaskB28P3G1.bnd capf hc a ha m hm
      simp only [Nat.cast_ofNat] at this
      exact this)
    (fun x hx => (paChk_spec _ _ (hpre x hx)).2.1) ws_0 IncompleteEntry28G0.top_all w
  have g1 := group28_sum (groups capf 28 28 29) 6 12 (by omega) (P28 capf 8)
    IncompleteMaskB28P8G0.MT IncompleteMaskB28P8G1.MT 1
    (fun a ha m hm => by
      have := IncompleteMaskB28P8G0.bnd capf hc a ha m hm
      simp only [Nat.cast_ofNat] at this
      exact this)
    (fun a ha m hm => by
      have := IncompleteMaskB28P8G1.bnd capf hc a ha m hm
      simp only [Nat.cast_ofNat] at this
      exact this)
    (fun x hx => (paChk_spec _ _ (hpre x hx)).2.2.1) ws_1 IncompleteEntry28G1.top_all w
  have g2 := group28_sum (groups capf 28 28 29) 13 29 (by omega) (P28 capf 15)
    IncompleteMaskB28P15G0.MT IncompleteMaskB28P15G1.MT 2
    (fun a ha m hm => by
      have := IncompleteMaskB28P15G0.bnd capf hc a ha m hm
      simp only [Nat.cast_ofNat] at this
      exact this)
    (fun a ha m hm => by
      have := IncompleteMaskB28P15G1.bnd capf hc a ha m hm
      simp only [Nat.cast_ofNat] at this
      exact this)
    (fun x hx => (paChk_spec _ _ (hpre x hx)).2.2.2) ws_2 IncompleteEntry28G2.top_all w
  refine (add_le_add g0 (add_le_add g1 g2)).trans ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  have e : ∀ t : ℕ × ℕ × ℕ,
      cw w 256 t * ((dg WY (List.getD (List.getD (List.getD TP5 t.1 []) 0 []) t.2.1 0) t.2.2 : ℚ≥0) / 2 ^ FT)
        + (cw w 256 t * ((dg WY (List.getD (List.getD (List.getD TP5 t.1 []) 1 []) t.2.1 0) t.2.2 : ℚ≥0) / 2 ^ FT)
          + cw w 256 t * ((dg WY (List.getD (List.getD (List.getD TP5 t.1 []) 2 []) t.2.1 0) t.2.2 : ℚ≥0) / 2 ^ FT))
      = cw w 256 t * ((rowNum (List.getD TP5 t.1 []) t.2.1 t.2.2 : ℚ≥0) / 2 ^ FT) := by
    intro t
    unfold rowNum
    push_cast
    rw [add_div, add_div, mul_add, mul_add, add_assoc]
  rw [sum_congr rfl fun t _ => e t, sum_product, sum_congr rfl fun x _ => sum_product _ _ _, sum_comm]
  refine sum_le_sum fun I hI => ?_
  rw [mem_range] at hI
  have hs := sum_shift_le I (w I) (fun x U => 256 * ((rowNum (List.getD TP5 x []) I U : ℚ≥0) / 2 ^ FT))
  refine le_trans (le_of_eq ?_) (hs.trans (sum_le_sum fun J hJ => mul_le_mul' le_rfl (e28_le I J hI (mem_range.mp hJ))))
  refine sum_congr rfl fun x _ => sum_congr rfl fun U _ => ?_
  dsimp only [cw]
  split_ifs
  · rw [mul_assoc]
  · rw [zero_mul]

include hc in
/-- **The entry of the two-block fold.**  For any family of blocks whose cuts 32 and 28 are the
blocks of the laws at capacity 29 and load 28, the entry of the exact fold `[32, 28]` from the seed
is at most the table `E28` under the entry weights. -/
theorem entry28_le (virt : ℕ → ℕ → ℚ≥0)
    (hv : ∀ i h, i + h ≤ 29 → virt i h * (h.factorial : ℚ≥0) ≤ (look Vs i h : ℚ≥0) * 2 ^ (11 * h) / 2 ^ FV)
    (blocks : ℕ → Block) (h32 : blocks 32 = block32 29 (groups capf 32 28 29))
    (h28 : blocks 28 = block28 29 (groups capf 28 28 29)) (w : ℕ → ℕ → ℚ≥0) :
    entry 29 w (foldVal (fun b => kernel (blocks b)) [32, 28] (seed virt))
      ≤ ∑ I ∈ range 30, ∑ J ∈ range 30, w I J * ((look E28 I J : ℚ≥0) / 2 ^ 120) := by
  refine (entry_fold_le blocks 32 28 29 w (reach32 capf hc virt hv blocks h32)).trans ?_
  rw [h28]
  exact collapsed28_le capf hc w

end Entry

#print axioms collapsed28_le
#print axioms entry28_le

end Uniform2754.IncompleteEntry28
