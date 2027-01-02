import Uniform2752FinalPProductRankCertKSound

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the final check of a packed slice certificate, run on the stored
(decoded) form of the last packed state instead of decoding the packed integers in the kernel.

`checkFromStoreK_sound : checkFromStoreK Bt Bs sh m kLo kHi L = true →
  checkFromStK Bt Bs sh m kLo kHi (encS Bt Bs L) = true`.

`checkFromStoreK` checks the two bounds of `L`, checks that every stored list is in balanced-digit form
(`storeOk`: keys strictly increasing and below `F = 16·(m + kHi) + 1`, coefficients nonzero with
`2·|c| < 2^B`), and then runs `checkFromAcc` on the stored lists directly (`finishD`). The digit form makes
`decodeK B F 0 (evK B p) = p` (`decodeK_evK`, from `decodeK_evO`), so `finishK` of `encS L` and `finishD`
of `L` have the same basis polynomials (`checkFromAcc_congr`). `checkFromAcc_eq_groups` writes
`checkFromAcc` as one `all` over its `(kIdx, outR)` groups (`groupList`), so a slice module can check each
group in its own declaration; `checkFromStoreK_of` assembles the four parts. No hypotheses. -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

/-- Balanced-digit form of one stored list, keys at least `k0`. -/
def storeOkP (B F : ℕ) : ℕ → PolyAB → Bool
  | _, [] => true
  | k0, (k, c) :: r =>
      decide (k0 ≤ k) && decide (k < F) && (c != 0) && decide (2 * c.natAbs < 2 ^ B) &&
        storeOkP B F (k + 1) r

def storeOk (Bt Bs F : ℕ) (A : List (List PolyAB) × List (List PolyAB)) : Bool :=
  A.1.all (fun tw => tw.all (storeOkP Bt F 0)) && A.2.all (fun tw => tw.all (storeOkP Bs F 0))

/-- `shfFinish` on stored lists. -/
def shfFinishD (targetM kLo : ℕ) : ℕ → List PolyAB → List PolyAB
  | _, [] => []
  | i, v :: r =>
      (if kLo + i == 0 then [] else filterActiveAB (kLo + i + targetM) 1 v) ::
        shfFinishD targetM kLo (i + 1) r

def finishD (targetM kLo : ℕ) (A : List (List PolyAB) × List (List PolyAB)) :
    List (List PolyAB) × List (List PolyAB) :=
  (A.1, A.2.map (shfFinishD targetM kLo 0))

def checkFromStoreK (Bt Bs sh targetM kLo kHi : ℕ) (L : StoreK) : Bool :=
  decide (2 * L.2.1 < 2 ^ Bt) && decide (2 * L.2.2 < 2 ^ Bs) &&
    storeOk Bt Bs (16 * (targetM + kHi) + 1) L.1 &&
    checkFromAcc sh targetM kLo kHi (finishD targetM kLo L.1)

theorem evK_eq_evO (B : ℕ) : ∀ p : PolyAB, evK B p = evO (Int.ofNat (2 ^ B)) 0 p
  | [] => rfl
  | (k, c) :: r => by
      have ih := evK_eq_evO B r
      simp only [evK, List.foldr_cons] at ih ⊢
      rw [ih]
      simp only [evO, List.map_cons, List.sum_cons, Nat.sub_zero, Int.ofNat_eq_natCast, Nat.cast_pow,
        pow_mul]
      push_cast
      ring

theorem storeOkP_spec (B F : ℕ) : ∀ (k0 : ℕ) (p : PolyAB), storeOkP B F k0 p = true →
    p.Pairwise (·.1 < ·.1) ∧ ∀ kv ∈ p, kv.2 ≠ 0 ∧ k0 ≤ kv.1 ∧ kv.1 < F ∧ 2 * kv.2.natAbs < 2 ^ B
  | _, [], _ => ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩
  | k0, (k, c) :: r, h => by
      simp only [storeOkP, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
      obtain ⟨ihp, ihm⟩ := storeOkP_spec B F (k + 1) r h5
      refine ⟨List.Pairwise.cons (fun u hu => ?_) ihp, fun kv hkv => ?_⟩
      · have := (ihm u hu).2.1; simp only; omega
      · rcases List.mem_cons.mp hkv with rfl | hkv
        · exact ⟨h3, h1, h2, h4⟩
        · obtain ⟨a1, a2, a3, a4⟩ := ihm kv hkv
          exact ⟨a1, by omega, a3, a4⟩

theorem decodeK_evK (B F : ℕ) (p : PolyAB) (h : storeOkP B F 0 p = true) :
    decodeK B F 0 (evK B p) = p := by
  obtain ⟨hp, hm⟩ := storeOkP_spec B F 0 p h
  rw [evK_eq_evO]
  exact decodeK_evO B F 0 p hp (fun kv hkv => by
    obtain ⟨a1, a2, a3, a4⟩ := hm kv hkv
    exact ⟨a1, a2, by omega, a4⟩)

theorem getD_of_all {α : Type} (P : α → Bool) (d : α) (hd : P d = true) :
    ∀ (l : List α) (i : ℕ), l.all P = true → P (l.getD i d) = true
  | [], i, _ => by rw [List.getD_nil]; exact hd
  | x :: _, 0, h => by simp only [List.all_cons, Bool.and_eq_true] at h; exact h.1
  | _ :: l, i + 1, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      rw [List.getD_cons_succ]; exact getD_of_all P d hd l i h.2

theorem shfFinishD_getD (m kLo : ℕ) :
    ∀ (tw : List PolyAB) (j i : ℕ), (shfFinishD m kLo j tw).getD i [] =
      if kLo + (j + i) == 0 then [] else filterActiveAB (kLo + (j + i) + m) 1 (tw.getD i [])
  | [], j, i => by simp [shfFinishD, filterActiveAB]
  | v :: r, j, 0 => by simp [shfFinishD]
  | v :: r, j, i + 1 => by
      rw [show shfFinishD m kLo j (v :: r) = _ :: shfFinishD m kLo (j + 1) r from rfl,
        List.getD_cons_succ, shfFinishD_getD m kLo r (j + 1) i, List.getD_cons_succ,
        show j + 1 + i = j + (i + 1) by omega]

/-- **Stored final check.** The final check on the stored form implies the packed final check. -/
theorem checkFromStoreK_sound (Bt Bs sh m kLo kHi : ℕ) (L : StoreK)
    (h : checkFromStoreK Bt Bs sh m kLo kHi L = true) :
    checkFromStK Bt Bs sh m kLo kHi (encS Bt Bs L) = true := by
  unfold checkFromStoreK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlt, hls⟩, hok⟩, hc⟩ := h
  unfold storeOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hok1, hok2⟩ := hok
  unfold checkFromStK
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨hlt, hls⟩, ?_⟩
  rw [← hc]
  refine checkFromAcc_congr sh m kLo kHi _ _ (fun b i => ?_) (fun b i => ?_)
  · rw [getBasisPoly_finish_fst]
    unfold encS getBasisPoly finishD
    simp only
    rw [getD_map' (fun tw : List PolyAB => tw.map (evK Bt)) [] [] rfl,
      getD_map' (evK Bt) [] 0 rfl]
    have hb := getD_of_all (fun tw : List PolyAB => tw.all (storeOkP Bt (16 * (m + kHi) + 1) 0)) []
      rfl L.1.1 b hok1
    exact decodeK_evK Bt _ _ (getD_of_all _ [] rfl _ i hb)
  · rw [getBasisPoly_finish_snd]
    unfold encS getBasisPoly finishD
    simp only
    rw [getD_map' (fun tw : List PolyAB => tw.map (evK Bs)) [] [] rfl,
      getD_map' (evK Bs) [] 0 rfl,
      getD_map' (shfFinishD m kLo 0) [] [] rfl, shfFinishD_getD]
    have hb := getD_of_all (fun tw : List PolyAB => tw.all (storeOkP Bs (16 * (m + kHi) + 1) 0)) []
      rfl L.1.2 b hok2
    rw [decodeK_evK Bs _ _ (getD_of_all _ [] rfl _ i hb)]
    simp

/-- The `(kIdx, outR)` groups that `checkFromAcc` runs over, in its order. -/
def groupList (sh targetM kLo kHi : ℕ) : List (ℕ × ℕ) :=
  (List.range (kHi + 1 - kLo)).flatMap fun kIdx =>
    (if sh < 4 || targetM == 0 then [0] else [0, 1, 2]).map fun outR => (kIdx, outR)

/-- `checkFromAcc` as one `all` over `groupList`, so each group can be checked in its own
declaration. -/
theorem checkFromAcc_eq_groups (sh m kLo kHi : ℕ) (A : List (List PolyAB) × List (List PolyAB)) :
    checkFromAcc sh m kLo kHi A = (groupList sh m kLo kHi).all fun g =>
      checkOneGroup sh g.2 (kLo + g.1) m (shapeRadix sh) A.1 A.2 g.1 := by
  unfold checkFromAcc groupList
  simp only [List.all_flatMap, List.all_map, Function.comp_def]

/-- `checkFromStoreK` from its four parts. -/
theorem checkFromStoreK_of (Bt Bs sh m kLo kHi : ℕ) (L : StoreK)
    (h1 : 2 * L.2.1 < 2 ^ Bt) (h2 : 2 * L.2.2 < 2 ^ Bs)
    (h3 : storeOk Bt Bs (16 * (m + kHi) + 1) L.1 = true)
    (h4 : checkFromAcc sh m kLo kHi (finishD m kLo L.1) = true) :
    checkFromStoreK Bt Bs sh m kLo kHi L = true := by
  unfold checkFromStoreK
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

end Uniform2754.ChainDetailed.Product.RankCert
