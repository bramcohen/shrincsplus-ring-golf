import Uniform2754IncompleteSeedStep
import Uniform2754IncompleteWordsBlock
import Uniform2754IncompleteTop32G0
import Uniform2754IncompleteTop32G1
import Uniform2754IncompleteTop32G2
/-!
The cut-32 step of the Incomplete suffix at load 28, as a stored vector (judeallred-f1, CH40b).

`Top32` is a stated vector on the states `(k, a, u)` with no name in the two oldest windows: the
sum over the three penalty groups of digit `u` of the stored row `(k, a)` of
`IncompleteTop32Data.TP`, over `2^128`.

`step32` proves that `Top32` dominates one cut-32 block (`IncompleteLaw.block32` at capacity 29
with the slot polynomials of `IncompleteSlots.groups` at load 28) applied to the seed, and
`reach32` restates it as a `Reach` over the one-block list `[32]`.

**Named inputs.**  Both theorems take two hypotheses, which the full proof has to close:

* `virt` with `hv`, the seed bound: the terminal value `virt i h` of `i` centers and `h` further
  names (`alias29_virtual`), times `h!`, is at most `Vs[i][h] · 2^(11 h) / 2^200` whenever
  `i + h ≤ 29`.  The seed table `IncompleteTop32Data.Vs` is stated data, not linked here to
  `alias29_virtual`.
* `capf` with `IncompleteSlotRoots.CapOk capf`: the capacity table where the slot roots read it.

Everything else is proved: the word table by `IncompleteWordsBlock.block32_word` and the rounding
of `IncompleteWordRound32`, the slot polynomials by the six mask modules of cut 32, the block sum
by `IncompleteSeedStep.groupValue_seed` and `IncompleteTopEval.KN_le`, and the stored rows by the
ninety kernel checks of `IncompleteTop32G{0,1,2}`.
-/
namespace Uniform2754.IncompleteTop32

open Finset BlockFold IncompleteBlockFold IncompleteSlots IncompleteCells IncompletePoly2
  IncompleteWordEval IncompleteMaskEval IncompleteMaskData IncompleteTopEval IncompleteSeedStep
  IncompleteLaw IncompleteWordInt IncompleteWordCert

/-! ### One group, with the tables abstract -/

/-- The mask tables by good flag. -/
def MTs (MTf MTt : List (List P2)) : Bool → List (List P2) := fun good => cond good MTt MTf

/-- The rounded word tables of `k` centers by good flag. -/
def Wks (Wr : List (List (List (List (List ℕ))))) (k : ℕ) : Bool → List (List (List ℕ)) :=
  fun good => List.getD (List.getD Wr good.toNat []) k []

theorem wq_Wks (Wr : List (List (List (List (List ℕ))))) (k : ℕ) (good : Bool) (a m i : ℕ) :
    wq k (Wks Wr k) good a m i
      = if k ≤ a then
          List.getD (List.getD (List.getD (List.getD (List.getD Wr good.toNat []) k []) (a - k) []) m []) i 0
        else 0 := by
  unfold wq Wks
  rw [getD_replicate_append]
  split_ifs
  · rfl
  · simp

theorem Dn_eq : Dn = (Cc : ℚ≥0) * 2 ^ FT := by
  have e : FV + FW + D = (FV + FW + D - FT) + FT := by rw [FV_eq, FW_eq, D_eq, FT_eq]
  unfold Dn Cc
  conv_lhs => rw [e]
  push_cast
  rw [pow_add, mul_assoc]

section Group

variable (B : Block) (hcap : B.cap = 29) (hret : B.ret = 2⁻¹ ^ 8) (hmerge : B.merge = true)
  (lo hi : ℕ) (hhi : hi ≤ 29) (P : Bool → ℕ → ℕ → SPoly) (virt : ℕ → ℕ → ℚ≥0) (Vs : List (List ℕ))
  (hvs : vsOk Vs = true)
  (hv : ∀ i h, i + h ≤ 29 → virt i h * (h.factorial : ℚ≥0) ≤ (look Vs i h : ℚ≥0) * 2 ^ (11 * h) / 2 ^ FV)
  (MTf MTt : List (List P2)) (Wr : List (List (List (List (List ℕ)))))
  (PAg : List (List ℕ)) (wsg : List ℕ) (TPg : List (List ℕ))
  (hword : ∀ good k n m i, k < 30 → k + n ≤ 29 → m < 16 → i ≤ k + n →
    B.word good m k n i
        ≤ ((List.getD (List.getD (List.getD (List.getD (List.getD Wr good.toNat []) k []) n []) m []) i 0 : ℕ)
            : ℚ≥0) / 2 ^ FW
      ∧ List.getD (List.getD (List.getD (List.getD (List.getD Wr good.toNat []) k []) n []) m []) i 0 < 2 ^ BW)
  (hbf : ∀ a ≤ 29, ∀ m < 16, Bnd (tabAt MTf a m) (P false m a) (29 - a)
    ∧ cellsOk (hm W Bb 30) (tabAt MTf a m) = true)
  (hbt : ∀ a ≤ 29, ∀ m < 16, Bnd (tabAt MTt a m) (P true m a) (29 - a)
    ∧ cellsOk (hm W Bb 30) (tabAt MTt a m) = true)
  (hpa : pnaDef lo hi Vs = PAg) (hpaok : paOk PAg = true) (hws : wsDef hi = wsg)
  (htop : ∀ k < 30, topChk k MTf MTt (List.getD (List.getD Wr 0 []) k []) (List.getD (List.getD Wr 1 []) k [])
    PAg wsg (List.getD TPg k []) = true)

include hcap hret hmerge hhi hvs hv hword hbf hbt hpa hpaok hws htop in
/-- **One penalty group on the seed is below its stored rows.** -/
theorem group_le (s : Cut) :
    groupValue B (grp lo hi P) (seed virt) s
      ≤ if s.c = 0 ∧ s.d = 0 then (dg WY (List.getD (List.getD TPg s.k []) s.a 0) s.u : ℚ≥0) / 2 ^ FT else 0 := by
  subst hpa hws
  refine (groupValue_seed B hcap hret hmerge lo hi P virt Vs (MTs MTf MTt) s (Wks Wr s.k) hv ?_ ?_).trans ?_
  · intro good a m i hka ha hm hia
    rw [wq_Wks, if_pos hka]
    exact (hword good s.k (a - s.k) m i (by omega) (by omega) hm (by omega)).1
  · intro good a ha m hm
    cases good
    · exact (hbf a ha m hm).1
    · exact (hbt a ha m hm).1
  · split_ifs with hs
    · by_cases hk : s.k + s.a + s.u ≤ 29
      · have hW : ∀ good a m i, a < 30 → m < 16 → i ≤ a → wq s.k (Wks Wr s.k) good a m i < 2 ^ BW := by
          intro good a m i ha hm hia
          rw [wq_Wks]
          split_ifs with h
          · exact (hword good s.k (a - s.k) m i (by omega) (by omega) hm (by omega)).2
          · positivity
        have hM : ∀ good, ∀ a ≤ 29, ∀ m < 16,
            cellsOk (hm W Bb 30) (tabAt (MTs MTf MTt good) a m) = true := by
          intro good a ha m hm
          cases good
          · exact (hbf a ha m hm).2
          · exact (hbt a ha m hm).2
        have h1 := KN_le lo hi s.k Vs (MTs MTf MTt) (Wks Wr s.k) hhi (vsOk_spec Vs hvs) hW hpaok hM s.a s.u
        have h2 := rows_spec s.k hi hhi (Tk s.k (MTs MTf MTt) (Wks Wr s.k) (pnaDef lo hi Vs))
          (List.getD TPg s.k []) (htop s.k (by omega)) s.a s.u hk
        have h3 := h1.trans h2
        have hD : (0 : ℚ≥0) < Dn := by rw [Dn_eq]; unfold Cc; positivity
        rw [div_le_div_iff₀ hD (by positivity), Dn_eq, ← mul_assoc]
        gcongr
        exact_mod_cast h3
      · rw [KN_zero lo hi s.k Vs (MTs MTf MTt) (Wks Wr s.k) s.a s.u (by omega)]
        simp
    · exact le_rfl

end Group

/-! ### The cut-32 block -/

open IncompleteTop32Data

/-- The rounded word table against the word table of the cut-32 block. -/
theorem word32 (gs : List Group) (good : Bool) (k n m i : ℕ) (hk : k < 30) (hn : k + n ≤ 29) (hm : m < 16)
    (hi : i ≤ k + n) :
    (block32 29 gs).word good m k n i
        ≤ ((List.getD (List.getD (List.getD (List.getD (List.getD IncompleteWordRound32.Wr good.toNat []) k [])
            n []) m []) i 0 : ℕ) : ℚ≥0) / 2 ^ FW
      ∧ List.getD (List.getD (List.getD (List.getD (List.getD IncompleteWordRound32.Wr good.toNat []) k [])
            n []) m []) i 0 < 2 ^ BW := by
  obtain ⟨h1, h2⟩ := IncompleteWordRound.wrChk_spec spec32 (2 ^ 560) 112 118 IncompleteWords32.W good k _
    (IncompleteWordRound32.wr_all good k hk) n hn m hm i hi
  rw [IncompleteWordsBlock.block32_word 29 gs good m k n i hm hn, FW_eq, BW_eq]
  exact ⟨IncompleteWordRound.wr_le spec32 (by decide) _ _ _ _ _ _ _ _ _ h1, h2⟩

/-- The stored row of group `g` at the state `s`. -/
noncomputable def row (g : ℕ) (s : Cut) : ℕ := List.getD (List.getD (List.getD TP g []) s.k []) s.a 0

/-- **The stored vector after the cut-32 block.**  States with a name in either of the two oldest
windows hold nothing. -/
noncomputable def Top32 : Vec Cut ℚ≥0 := fun s =>
  if s.c = 0 ∧ s.d = 0 then
    ((dg WY (row 0 s) s.u + dg WY (row 1 s) s.u + dg WY (row 2 s) s.u : ℕ) : ℚ≥0) / 2 ^ FT
  else 0

/-- The slot polynomials of a penalty at cut 32, load 28. -/
noncomputable def P32 (capf : ℕ → ℕ → ℕ → ℕ) (pen : ℚ≥0) : Bool → ℕ → ℕ → SPoly := fun good m a =>
  maskPoly (fun i p => slot capf pen good (i + 1) (32 + i + 1) 28 p) (slotsOf m) a

theorem groupOf_eq (capf : ℕ → ℕ → ℕ → ℕ) (lo hi : ℕ) (hhi : hi ≤ 29) (pen : ℚ≥0) :
    groupOf capf 32 28 29 lo hi pen = grp lo hi (P32 capf pen) := by
  unfold groupOf grp P32
  rw [Nat.min_eq_right hhi]

section Step

variable (capf : ℕ → ℕ → ℕ → ℕ) (hc : IncompleteSlotRoots.CapOk capf) (virt : ℕ → ℕ → ℚ≥0)
  (hv : ∀ i h, i + h ≤ 29 → virt i h * (h.factorial : ℚ≥0) ≤ (look Vs i h : ℚ≥0) * 2 ^ (11 * h) / 2 ^ FV)

include hc hv in
/-- **The cut-32 step.**  One cut-32 block on the seed is below the stored vector. -/
theorem step32 : Vle (kernel (block32 29 (groups capf 32 28 29)) (seed virt)) Top32 := by
  intro s
  have g0 := group_le (block32 29 (groups capf 32 28 29)) rfl rfl rfl 0 5 (by omega) (P32 capf 3) virt Vs
    vs_ok hv IncompleteMaskB32P3G0.MT IncompleteMaskB32P3G1.MT IncompleteWordRound32.Wr
    (List.getD PA 0 []) (List.getD WS 0 []) (List.getD TP 0 [])
    (fun good k n m i hk hn hm hi => word32 _ good k n m i hk hn hm hi)
    (fun a ha m hm => by
      have := IncompleteMaskB32P3G0.bnd capf hc a ha m hm
      simp only [Nat.cast_ofNat] at this
      exact this)
    (fun a ha m hm => by
      have := IncompleteMaskB32P3G1.bnd capf hc a ha m hm
      simp only [Nat.cast_ofNat] at this
      exact this)
    pa_0 paok_0 ws_0 IncompleteTop32G0.top_all s
  have g1 := group_le (block32 29 (groups capf 32 28 29)) rfl rfl rfl 6 12 (by omega) (P32 capf 8) virt Vs
    vs_ok hv IncompleteMaskB32P8G0.MT IncompleteMaskB32P8G1.MT IncompleteWordRound32.Wr
    (List.getD PA 1 []) (List.getD WS 1 []) (List.getD TP 1 [])
    (fun good k n m i hk hn hm hi => word32 _ good k n m i hk hn hm hi)
    (fun a ha m hm => by
      have := IncompleteMaskB32P8G0.bnd capf hc a ha m hm
      simp only [Nat.cast_ofNat] at this
      exact this)
    (fun a ha m hm => by
      have := IncompleteMaskB32P8G1.bnd capf hc a ha m hm
      simp only [Nat.cast_ofNat] at this
      exact this)
    pa_1 paok_1 ws_1 IncompleteTop32G1.top_all s
  have g2 := group_le (block32 29 (groups capf 32 28 29)) rfl rfl rfl 13 29 (by omega) (P32 capf 15) virt Vs
    vs_ok hv IncompleteMaskB32P15G0.MT IncompleteMaskB32P15G1.MT IncompleteWordRound32.Wr
    (List.getD PA 2 []) (List.getD WS 2 []) (List.getD TP 2 [])
    (fun good k n m i hk hn hm hi => word32 _ good k n m i hk hn hm hi)
    (fun a ha m hm => by
      have := IncompleteMaskB32P15G0.bnd capf hc a ha m hm
      simp only [Nat.cast_ofNat] at this
      exact this)
    (fun a ha m hm => by
      have := IncompleteMaskB32P15G1.bnd capf hc a ha m hm
      simp only [Nat.cast_ofNat] at this
      exact this)
    pa_2 paok_2 ws_2 IncompleteTop32G2.top_all s
  rw [← groupOf_eq capf 0 5 (by omega)] at g0
  rw [← groupOf_eq capf 6 12 (by omega)] at g1
  rw [← groupOf_eq capf 13 29 (by omega)] at g2
  have e : kernel (block32 29 (groups capf 32 28 29)) (seed virt) s
      = groupValue (block32 29 (groups capf 32 28 29)) (groupOf capf 32 28 29 0 5 3) (seed virt) s
        + (groupValue (block32 29 (groups capf 32 28 29)) (groupOf capf 32 28 29 6 12 8) (seed virt) s
        + (groupValue (block32 29 (groups capf 32 28 29)) (groupOf capf 32 28 29 13 29 15) (seed virt) s + 0)) :=
    rfl
  rw [e, add_zero]
  refine (add_le_add g0 (add_le_add g1 g2)).trans ?_
  unfold Top32 row
  split_ifs
  · push_cast
    rw [add_div, add_div, add_assoc]
  · simp

include hc hv in
/-- **The cut-32 step as a chain.**  For any family of blocks whose cut 32 is the block of the
law at capacity 29 and load 28, the one-block chain `[32]` takes the seed to `Top32`. -/
theorem reach32 (blocks : ℕ → Block) (h32 : blocks 32 = block32 29 (groups capf 32 28 29)) :
    Reach (fun b => kernel (blocks b)) [32] (seed virt) Top32 := by
  refine ⟨Top32, ?_, Vle_refl _⟩
  show Vle (kernel (blocks 32) (seed virt)) Top32
  rw [h32]
  exact step32 capf hc virt hv

end Step

#print axioms step32
#print axioms reach32

end Uniform2754.IncompleteTop32
