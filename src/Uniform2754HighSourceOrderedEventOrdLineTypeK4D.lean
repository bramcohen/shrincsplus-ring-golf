import Uniform2754HighSourceOrderedEventOrdLineTypeK3
import Uniform2754HighSourceOrderedEventOrdCertTableK4
import Uniform2754HighSourceOrderedEventOrdDoubledShape
/-!
Line patterns with doubled sites: the typing function for stage 2 and its grammar lemma on the K4 table (danieljperry-c1).
DRAFT, checked standalone against the K4 grammar (not built in the chain).  No `sorry`.  Additive, new names.
No blanket Mathlib import.  Imports OrdLineTypeK3 (`Pat`, `hrCap`, `eK`), OrdCertTableK4 (`TyK4`, `certScK4`) and OrdDoubledShape (`llKind`, amine).

A doubled site is a heavy site that is at the same time a root-kid site and a kid of the current slice; `D j` marks the
doubled sites of the line.  Hypotheses (`DblOk`): the doubled sites are heavy and two doubled sites are at distance
exactly `2`.  Types (K4 kind numbers): a pair (two doubled sites with a heavy site between them) is `DL_d, MK_d, DS_d`
(kinds 8, 7, 6), an isolated doubled site `DS_d`, the (at most) eight heavy sites left of a doubled site are `LL_d (m)`
(kinds 24..34, 40, 41 via Amine's `llKind`) resp. `LS_d (m)` (kinds 11..23), `m` the distance; `d` is the depth `eK` of the
rightmost doubled site.  Everything else is typed as in stage 1 (`tyK3`): `K_e`, `B`, `Z`, `BK`, `Bp`, `CB`, `VB`.
`scanD` scans (fuel 8) for the nearest doubled site along heavy sites.  Main results:
`tyK4D_valid` (all types valid), `tyK4D_sc` (the successor relation `certScK4` holds along the line, for a quiet cut).
The raw successor facts with symbolic depths are bounded instances checked by `decide` (no `native_decide`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### Stage 2: doubled sites

A doubled site is a heavy site that is at the same time a root-kid site and a kid of the current slice.  `D j` marks the
doubled sites of the line.  The doubled sites are heavy, there are at most two of them and two doubled sites are at
distance exactly `2`.  A pair (two doubled sites with a heavy site between them) is typed `DL_d, MK_d, DS_d`, an isolated
doubled site `DS_d`, and the (at most) eight heavy sites left of a doubled site are typed `LL_d (m)` resp. `LS_d (m)`
with `m` the distance.  Everything else is typed as in stage 1. -/

/-- The scan for the nearest doubled site: `scanD p D m j = some k` when the sites `j, .., j + k` are heavy, `j + k` is
the first doubled one among them and `k < m`; `none` otherwise. -/
def scanD (p : Pat) (D : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | m + 1, j => if p.hv j then (if D j then some 0 else (scanD p D m (j + 1)).map (· + 1)) else none

theorem scanD_spec (p : Pat) (D : ℕ → Bool) : ∀ m j k, scanD p D m j = some k ↔
    k < m ∧ (∀ i, i ≤ k → p.hv (j + i) = true) ∧ D (j + k) = true ∧ ∀ i, i < k → D (j + i) = false := by
  intro m
  induction m with
  | zero => intro j k; simp [scanD]
  | succ m ih =>
    intro j k
    by_cases hv : p.hv j = true
    · by_cases hD : D j = true
      · rw [scanD, if_pos hv, if_pos hD]
        constructor
        · intro h
          have hk : 0 = k := by simpa using h
          subst hk
          refine ⟨by omega, ?_, by simpa using hD, ?_⟩
          · intro i hi
            have : i = 0 := by omega
            subst this
            simpa using hv
          · intro i hi; omega
        · rintro ⟨_, _, _, h4⟩
          rcases k with _ | k
          · rfl
          · have := h4 0 (by omega)
            simp at this
            rw [this] at hD
            exact absurd hD (by simp)
      · have hD' : D j = false := by simpa using hD
        rw [scanD, if_pos hv, if_neg (by simp [hD'])]
        constructor
        · intro h
          rcases hs : scanD p D m (j + 1) with _ | a
          · rw [hs] at h; simp at h
          · rw [hs] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨h1, h2, h3, h4⟩ := (ih (j + 1) a).1 hs
            refine ⟨by omega, ?_, ?_, ?_⟩
            · intro i hi
              rcases i with _ | i
              · simpa using hv
              · have := h2 i (by omega)
                rw [show j + (i + 1) = j + 1 + i by omega]
                exact this
            · rw [show j + (a + 1) = j + 1 + a by omega]; exact h3
            · intro i hi
              rcases i with _ | i
              · simpa using hD'
              · have := h4 i (by omega)
                rw [show j + (i + 1) = j + 1 + i by omega]
                exact this
        · rintro ⟨h1, h2, h3, h4⟩
          rcases k with _ | k
          · simp at h3
            rw [h3] at hD'
            simp at hD'
          · have : scanD p D m (j + 1) = some k := by
              refine (ih (j + 1) k).2 ⟨by omega, ?_, ?_, ?_⟩
              · intro i hi
                have := h2 (i + 1) (by omega)
                rw [show j + (i + 1) = j + 1 + i by omega] at this
                exact this
              · have := h3
                rw [show j + (k + 1) = j + 1 + k by omega] at this
                exact this
              · intro i hi
                have := h4 (i + 1) (by omega)
                rw [show j + (i + 1) = j + 1 + i by omega] at this
                exact this
            rw [this]
            rfl
    · have hv' : p.hv j = false := by simpa using hv
      rw [scanD, if_neg (by simp [hv'])]
      constructor
      · intro h; simp at h
      · rintro ⟨_, h2, _, _⟩
        have := h2 0 (by omega)
        simp at this
        rw [this] at hv'
        simp at hv'

theorem scanD_lt (p : Pat) (D : ℕ → Bool) (m j k : ℕ) (h : scanD p D m j = some k) : k < m :=
  ((scanD_spec p D m j k).1 h).1

/-- A heavy count with less fuel is the capped count. -/
theorem hrCap_min (p : Pat) : ∀ n k j, hrCap p n j = min (hrCap p (n + k) j) n := by
  intro n k
  induction k with
  | zero => intro j; have := hrCap_le p n j; simp; omega
  | succ k ih =>
    intro j
    rw [ih j]
    rcases Nat.lt_or_ge (hrCap p (n + k) j) (n + k) with h | h
    · rw [show n + (k + 1) = n + k + 1 by omega, hrCap_succ_of_lt p (n + k) j h]
    · have h1 := hrCap_le p (n + k) j
      have h2 := hrCap_succ_le p (n + k) j
      have h3 := hrCap_le_succ p (n + k) j
      rw [show n + (k + 1) = n + k + 1 by omega]
      omega

/-- A heavy count across a known heavy prefix. -/
theorem hrCap_prefix (p : Pat) : ∀ a n j, (∀ i, i < a → p.hv (j + i) = true) → hrCap p (a + n) j = a + hrCap p n (j + a) := by
  intro a
  induction a with
  | zero => intro n j _; simp
  | succ a ih =>
    intro n j h
    have h0 : p.hv j = true := by simpa using h 0 (by omega)
    rw [show a + 1 + n = (a + n) + 1 by omega, hrCap_of_hv p _ j h0, ih n (j + 1) (fun i hi => by
      have := h (i + 1) (by omega)
      rw [show j + (i + 1) = j + 1 + i by omega] at this
      exact this), show j + 1 + a = j + (a + 1) by omega]
    omega

/-- The depth counts down along a heavy stretch (with the cap at `12`). -/
theorem dnK4_eK (p : Pat) (j : ℕ) (h0 : p.hv j = true) (h1 : p.hv (j + 1) = true) :
    dnK4 (eK p j) (eK p (j + 1)) = true := by
  have hm : hrCap p 12 (j + 1) = min (hrCap p 13 (j + 1)) 12 := by
    have := hrCap_min p 12 1 (j + 1); simpa only [Nat.reduceAdd] using this
  have hle := hrCap_le p 13 (j + 1)
  have hpos := (hrCap_pos_iff p 12 (j + 1)).2 h1
  simp only [Nat.reduceAdd] at hpos
  unfold eK
  rw [hrCap_of_hv p 12 j h0]
  simp only [dnK4, beq_iff_eq, Nat.add_sub_cancel_left]
  split_ifs <;> simp only [beq_iff_eq, Bool.or_eq_true] <;> omega

theorem eK_eq_zero_iff (p : Pat) (j : ℕ) (h0 : p.hv j = true) : eK p j = 0 ↔ p.hv (j + 1) = false := by
  unfold eK
  rw [hrCap_of_hv p 12 j h0]
  constructor
  · intro h
    by_contra hc
    have := (hrCap_pos_iff p 11 (j + 1)).2 (by simpa using hc)
    simp only [Nat.reduceAdd] at this
    omega
  · intro h
    rw [hrCap_of_not_hv p _ _ h]

/-- The depth of the `K` site nine sites left of an isolated doubled site. -/
theorem eK_LS (p : Pat) (j : ℕ) (hall : ∀ i, i ≤ 9 → p.hv (j + i) = true) :
    eK p j = min (eK p (j + 9) + 9) 12 := by
  have h1 : hrCap p 13 j = 9 + hrCap p 4 (j + 9) := hrCap_prefix p 9 4 j (fun i hi => hall i (by omega))
  have h2 : hrCap p 4 (j + 9) = min (hrCap p 13 (j + 9)) 4 := hrCap_min p 4 9 (j + 9)
  have h3 := (hrCap_pos_iff p 12 (j + 9)).2 (hall 9 le_rfl)
  simp only [Nat.reduceAdd] at h3
  unfold eK
  omega

/-- The depth of the `K` site nine sites left of the left site of a doubled pair. -/
theorem eK_LL (p : Pat) (j : ℕ) (hall : ∀ i, i ≤ 11 → p.hv (j + i) = true) :
    eK p j = min (eK p (j + 11) + 11) 12 := by
  have h1 : hrCap p 13 j = 11 + hrCap p 2 (j + 11) := hrCap_prefix p 11 2 j (fun i hi => hall i (by omega))
  have h2 : hrCap p 2 (j + 11) = min (hrCap p 13 (j + 11)) 2 := hrCap_min p 2 11 (j + 11)
  have h3 := (hrCap_pos_iff p 12 (j + 11)).2 (hall 11 le_rfl)
  simp only [Nat.reduceAdd] at h3
  unfold eK
  omega

theorem llKind_lt (d : ℕ) (hd : d ≤ 12) : llKind d < 42 := by
  unfold llKind; split_ifs <;> omega

/-- The left site of a doubled pair: `j` and `j + 2` doubled, `j + 1` heavy. -/
def leftPair (p : Pat) (D : ℕ → Bool) (j : ℕ) : Bool := D j && p.hv (j + 1) && D (j + 2)

/-- The middle site of a doubled pair. -/
def midPair (D : ℕ → Bool) (j : ℕ) : Bool := decide (1 ≤ j) && D (j - 1) && D (j + 1)

/-- The type of a heavy site when doubled sites are allowed: `DL_d` / `DS_d` at a doubled site, `MK_d` between the two
sites of a pair, `LL_d (m)` / `LS_d (m)` at distance `m ≤ 8` left of a pair / an isolated doubled site, else `K_e`. -/
def hvTyD (p : Pat) (D : ℕ → Bool) (j : ℕ) : TyK4 :=
  if D j then
    (if leftPair p D j then ((8 : Fin 42), ⟨eK p (j + 2), by have := eK_le p (j + 2); omega⟩)
     else ((6 : Fin 42), ⟨eK p j, by have := eK_le p j; omega⟩))
  else if midPair D j then ((7 : Fin 42), ⟨eK p (j + 1), by have := eK_le p (j + 1); omega⟩)
  else match scanD p D 8 (j + 1) with
    | some k =>
      if leftPair p D (j + 1 + k) then
        (⟨llKind (eK p (j + 1 + k + 2)), llKind_lt _ (eK_le p _)⟩, ⟨min (k + 1) 12, by omega⟩)
      else (⟨11 + eK p (j + 1 + k), by have := eK_le p (j + 1 + k); omega⟩, ⟨min (k + 1) 12, by omega⟩)
    | none => ((2 : Fin 42), ⟨eK p j, by have := eK_le p j; omega⟩)

/-- The typing function with doubled sites (`D j` marks the doubled sites); as `tyK3` away from heavy sites. -/
def tyK4D (p : Pat) (D : ℕ → Bool) (j : ℕ) : TyK4 :=
  if j = 2048 then cbK4
  else if 2049 ≤ j then vbK4
  else if p.zero j then ((1 : Fin 42), (0 : Fin 13))
  else if p.hit j then hvTyD p D j
  else if p.hv (j + 1) then ((35 : Fin 42), (0 : Fin 13))
  else if j = 2047 then ((38 : Fin 42), (0 : Fin 13))
  else ((0 : Fin 42), (0 : Fin 13))

theorem hvTyD_DL (p : Pat) (D : ℕ → Bool) (j : ℕ) (hL : leftPair p D j = true) :
    hvTyD p D j = ((8 : Fin 42), ⟨eK p (j + 2), by have := eK_le p (j + 2); omega⟩) := by
  have hD : D j = true := by simp [leftPair] at hL; exact hL.1.1
  simp only [hvTyD, hD, hL, if_true]

theorem hvTyD_DS (p : Pat) (D : ℕ → Bool) (j : ℕ) (hD : D j = true) (hL : leftPair p D j = false) :
    hvTyD p D j = ((6 : Fin 42), ⟨eK p j, by have := eK_le p j; omega⟩) := by
  simp only [hvTyD, hD, hL, if_true, Bool.false_eq_true, if_false]

theorem hvTyD_MK (p : Pat) (D : ℕ → Bool) (j : ℕ) (hD : D j = false) (hm : midPair D j = true) :
    hvTyD p D j = ((7 : Fin 42), ⟨eK p (j + 1), by have := eK_le p (j + 1); omega⟩) := by
  simp only [hvTyD, hD, hm, if_true, Bool.false_eq_true, if_false]

theorem hvTyD_LL (p : Pat) (D : ℕ → Bool) (j k : ℕ) (hD : D j = false) (hm : midPair D j = false)
    (hs : scanD p D 8 (j + 1) = some k) (hL : leftPair p D (j + 1 + k) = true) :
    hvTyD p D j = (⟨llKind (eK p (j + 1 + k + 2)), llKind_lt _ (eK_le p _)⟩, ⟨min (k + 1) 12, by omega⟩) := by
  simp only [hvTyD, hD, hm, hs, hL, if_true, Bool.false_eq_true, if_false]

theorem hvTyD_LS (p : Pat) (D : ℕ → Bool) (j k : ℕ) (hD : D j = false) (hm : midPair D j = false)
    (hs : scanD p D 8 (j + 1) = some k) (hL : leftPair p D (j + 1 + k) = false) :
    hvTyD p D j = (⟨11 + eK p (j + 1 + k), by have := eK_le p (j + 1 + k); omega⟩, ⟨min (k + 1) 12, by omega⟩) := by
  simp only [hvTyD, hD, hm, hs, hL, Bool.false_eq_true, if_false]

theorem hvTyD_K (p : Pat) (D : ℕ → Bool) (j : ℕ) (hD : D j = false) (hm : midPair D j = false)
    (hs : scanD p D 8 (j + 1) = none) :
    hvTyD p D j = ((2 : Fin 42), ⟨eK p j, by have := eK_le p j; omega⟩) := by
  simp only [hvTyD, hD, hm, hs, Bool.false_eq_true, if_false]

/-! Raw successor facts with symbolic depths (bounded instances by `decide`). -/

theorem raw_LL_step (d m : ℕ) (hd : d ≤ 12) (hm : 1 ≤ m) (hm8 : m ≤ 8) :
    certScK4Raw (llKind d) (m + 1) (llKind d) m = true := by
  have h : ∀ d, d < 13 → ∀ m, m < 9 → 1 ≤ m → certScK4Raw (llKind d) (m + 1) (llKind d) m = true := by decide
  exact h d (by omega) m (by omega) hm

theorem raw_LS_step (d m : ℕ) (hd : d ≤ 12) (hm : 1 ≤ m) (hm8 : m ≤ 8) : certScK4Raw (11 + d) (m + 1) (11 + d) m = true := by
  have h : ∀ d, d < 13 → ∀ m, m < 9 → 1 ≤ m → certScK4Raw (11 + d) (m + 1) (11 + d) m = true := by decide
  exact h d (by omega) m (by omega) hm

theorem raw_K_K (e1 e2 : ℕ) (h1 : e1 ≠ 0) (h : dnK4 e1 e2 = true) : certScK4Raw 2 e1 2 e2 = true := by
  simp [certScK4Raw, h1, h]

theorem raw_DS_K (e1 e2 : ℕ) (h1 : e1 ≠ 0) (h : dnK4 e1 e2 = true) : certScK4Raw 6 e1 2 e2 = true := by
  simp [certScK4Raw, h1, h]

theorem raw_K_LS (d : ℕ) (hd : d ≤ 12) : certScK4Raw 2 (min (d + 9) 12) (11 + d) 8 = true := by
  have h : ∀ d, d < 13 → certScK4Raw 2 (min (d + 9) 12) (11 + d) 8 = true := by decide
  exact h d (by omega)

theorem raw_K_LL (d : ℕ) (hd : d ≤ 12) : certScK4Raw 2 (min (d + 11) 12) (llKind d) 8 = true := by
  have h : ∀ d, d < 13 → certScK4Raw 2 (min (d + 11) 12) (llKind d) 8 = true := by decide
  exact h d (by omega)

theorem raw_LL_DL (d : ℕ) (hd : d ≤ 12) : certScK4Raw (llKind d) 1 8 d = true := by
  have h : ∀ d, d < 13 → certScK4Raw (llKind d) 1 8 d = true := by decide
  exact h d (by omega)

theorem raw_LS_DS (d : ℕ) (hd : d ≤ 12) : certScK4Raw (11 + d) 1 6 d = true := by
  have h : ∀ d, d < 13 → certScK4Raw (11 + d) 1 6 d = true := by decide
  exact h d (by omega)

theorem raw_DL_MK (d : ℕ) (hd : d ≤ 12) : certScK4Raw 8 d 7 d = true := by
  have h : ∀ d, d < 13 → certScK4Raw 8 d 7 d = true := by decide
  exact h d (by omega)

theorem raw_MK_DS (d : ℕ) (hd : d ≤ 12) : certScK4Raw 7 d 6 d = true := by
  have h : ∀ d, d < 13 → certScK4Raw 7 d 6 d = true := by decide
  exact h d (by omega)

theorem raw_bg (k1 k2 : ℕ) (h1 : k1 = 0 ∨ k1 = 1 ∨ k1 = 2 ∨ k1 = 6) (h2 : k2 = 0 ∨ k2 = 1 ∨ k2 = 35 ∨ k2 = 38) :
    certScK4Raw k1 0 k2 0 = true := by
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;> decide

theorem raw_start (k1 k2 e2 : ℕ) (h1 : k1 = 1 ∨ k1 = 35) (h2 : startK4 k2 = true) : certScK4Raw k1 0 k2 e2 = true := by
  rcases h1 with rfl | rfl <;> simp [certScK4Raw, h2]

theorem raw_Z_CB : certScK4Raw 1 0 36 0 = true := by decide
theorem raw_Bp_CB : certScK4Raw 38 0 36 0 = true := by decide
theorem raw_CB_VB : certScK4Raw 36 0 37 0 = true := by decide

/-- The start kinds of the heavy types. -/
theorem start_of (k : ℕ) (h : k = 2 ∨ k = 6 ∨ k = 8 ∨ (11 ≤ k ∧ k ≤ 23)) : startK4 k = true := by
  simp [startK4]; omega

theorem start_LL (d : ℕ) (hd : d ≤ 12) : startK4 (llKind d) = true := by
  have h : ∀ d, d < 13 → startK4 (llKind d) = true := by decide
  exact h d (by omega)

/-! ### The grammar lemma for the typing function with doubled sites -/

/-- The hypotheses on the doubled sites: heavy and pairwise at distance `2`. -/
structure DblOk (p : Pat) (D : ℕ → Bool) : Prop where
  hv : ∀ j, D j = true → p.hv j = true
  two : ∀ t t', D t = true → D t' = true → t = t' ∨ t' = t + 2 ∨ t = t' + 2

theorem leftPair_iff (p : Pat) (D : ℕ → Bool) (j : ℕ) :
    leftPair p D j = true ↔ (D j = true ∧ p.hv (j + 1) = true) ∧ D (j + 2) = true := by
  simp [leftPair]

theorem midPair_iff (D : ℕ → Bool) (j : ℕ) : midPair D j = true ↔ (1 ≤ j ∧ D (j - 1) = true) ∧ D (j + 1) = true := by
  simp [midPair]

theorem hv_split (p : Pat) (j : ℕ) (h : p.hv j = true) : p.hit j = true ∧ p.zero j = false := by
  simpa [Pat.hv] using h

theorem hit_false_of (p : Pat) (j : ℕ) (h : p.hv j = false) (hz : p.zero j = false) : p.hit j = false := by
  simpa [Pat.hv, hz] using h

theorem hvTyD_DL_val (p : Pat) (D : ℕ → Bool) (j : ℕ) (hL : leftPair p D j = true) :
    (hvTyD p D j).1.val = 8 ∧ (hvTyD p D j).2.val = eK p (j + 2) := by
  rw [hvTyD_DL p D j hL]; exact ⟨rfl, rfl⟩

theorem hvTyD_DS_val (p : Pat) (D : ℕ → Bool) (j : ℕ) (hD : D j = true) (hL : leftPair p D j = false) :
    (hvTyD p D j).1.val = 6 ∧ (hvTyD p D j).2.val = eK p j := by
  rw [hvTyD_DS p D j hD hL]; exact ⟨rfl, rfl⟩

theorem hvTyD_MK_val (p : Pat) (D : ℕ → Bool) (j : ℕ) (hD : D j = false) (hm : midPair D j = true) :
    (hvTyD p D j).1.val = 7 ∧ (hvTyD p D j).2.val = eK p (j + 1) := by
  rw [hvTyD_MK p D j hD hm]; exact ⟨rfl, rfl⟩

theorem hvTyD_LL_val (p : Pat) (D : ℕ → Bool) (j k : ℕ) (hD : D j = false) (hm : midPair D j = false)
    (hs : scanD p D 8 (j + 1) = some k) (hL : leftPair p D (j + 1 + k) = true) :
    (hvTyD p D j).1.val = llKind (eK p (j + 1 + k + 2)) ∧ (hvTyD p D j).2.val = min (k + 1) 12 := by
  rw [hvTyD_LL p D j k hD hm hs hL]; exact ⟨rfl, rfl⟩

theorem hvTyD_LS_val (p : Pat) (D : ℕ → Bool) (j k : ℕ) (hD : D j = false) (hm : midPair D j = false)
    (hs : scanD p D 8 (j + 1) = some k) (hL : leftPair p D (j + 1 + k) = false) :
    (hvTyD p D j).1.val = 11 + eK p (j + 1 + k) ∧ (hvTyD p D j).2.val = min (k + 1) 12 := by
  rw [hvTyD_LS p D j k hD hm hs hL]; exact ⟨rfl, rfl⟩

theorem hvTyD_K_val (p : Pat) (D : ℕ → Bool) (j : ℕ) (hD : D j = false) (hm : midPair D j = false)
    (hs : scanD p D 8 (j + 1) = none) : (hvTyD p D j).1.val = 2 ∧ (hvTyD p D j).2.val = eK p j := by
  rw [hvTyD_K p D j hD hm hs]; exact ⟨rfl, rfl⟩

/-- Bounded instances of the validity predicate. -/
theorem valid_LL (d m : ℕ) (hd : d ≤ 12) (hm : 1 ≤ m) (hm8 : m ≤ 8) : validK4 (llKind d) m = true := by
  have h : ∀ d, d < 13 → ∀ m, m < 9 → 1 ≤ m → validK4 (llKind d) m = true := by decide
  exact h d (by omega) m (by omega) hm

theorem valid_LS (d m : ℕ) (hd : d ≤ 12) (hm : 1 ≤ m) (hm8 : m ≤ 8) : validK4 (11 + d) m = true := by
  have h : ∀ d, d < 13 → ∀ m, m < 9 → 1 ≤ m → validK4 (11 + d) m = true := by decide
  exact h d (by omega) m (by omega) hm

theorem valid_e10 (k d : ℕ) (hk : k = 7 ∨ k = 8) (hd : d ≤ 12) : validK4 k d = true := by
  have h : ∀ d, d < 13 → validK4 7 d = true ∧ validK4 8 d = true := by decide
  rcases hk with rfl | rfl
  · exact (h d (by omega)).1
  · exact (h d (by omega)).2

theorem valid_e12 (k d : ℕ) (hk : k = 2 ∨ k = 6) (hd : d ≤ 12) : validK4 k d = true := by
  have h : ∀ d, d < 13 → validK4 2 d = true ∧ validK4 6 d = true := by decide
  rcases hk with rfl | rfl
  · exact (h d (by omega)).1
  · exact (h d (by omega)).2

/-- The heavy types are valid. -/
theorem hvTyD_valid (p : Pat) (D : ℕ → Bool) (j : ℕ) :
    validK4 (hvTyD p D j).1.val (hvTyD p D j).2.val = true := by
  by_cases hDj : D j = true
  · by_cases hL : leftPair p D j = true
    · obtain ⟨a1, a2⟩ := hvTyD_DL_val p D j hL
      rw [a1, a2]
      exact valid_e10 _ _ (Or.inr rfl) (eK_le p _)
    · obtain ⟨a1, a2⟩ := hvTyD_DS_val p D j hDj (by simpa using hL)
      rw [a1, a2]
      exact valid_e12 _ _ (Or.inr rfl) (eK_le p j)
  · have hDj' : D j = false := by simpa using hDj
    by_cases hm : midPair D j = true
    · obtain ⟨a1, a2⟩ := hvTyD_MK_val p D j hDj' hm
      rw [a1, a2]
      exact valid_e10 _ _ (Or.inl rfl) (eK_le p _)
    · have hm' : midPair D j = false := by simpa using hm
      rcases hs : scanD p D 8 (j + 1) with _ | k
      · obtain ⟨a1, a2⟩ := hvTyD_K_val p D j hDj' hm' hs
        rw [a1, a2]
        exact valid_e12 _ _ (Or.inl rfl) (eK_le p j)
      · obtain ⟨hk, _, _, _⟩ := (scanD_spec p D 8 (j + 1) k).1 hs
        by_cases hL : leftPair p D (j + 1 + k) = true
        · obtain ⟨a1, a2⟩ := hvTyD_LL_val p D j k hDj' hm' hs hL
          rw [a1, a2]
          exact valid_LL _ _ (eK_le p _) (by omega) (by omega)
        · obtain ⟨a1, a2⟩ := hvTyD_LS_val p D j k hDj' hm' hs (by simpa using hL)
          rw [a1, a2]
          exact valid_LS _ _ (eK_le p _) (by omega) (by omega)

/-- The heavy types other than `MK` can start a stretch. -/
theorem hvTyD_start (p : Pat) (D : ℕ → Bool) (j : ℕ) (hm : midPair D j = false) :
    startK4 (hvTyD p D j).1.val = true := by
  by_cases hDj : D j = true
  · by_cases hL : leftPair p D j = true
    · rw [(hvTyD_DL_val p D j hL).1]; decide
    · rw [(hvTyD_DS_val p D j hDj (by simpa using hL)).1]; decide
  · have hDj' : D j = false := by simpa using hDj
    rcases hs : scanD p D 8 (j + 1) with _ | k
    · rw [(hvTyD_K_val p D j hDj' hm hs).1]; decide
    · by_cases hL : leftPair p D (j + 1 + k) = true
      · rw [(hvTyD_LL_val p D j k hDj' hm hs hL).1]
        exact start_LL _ (eK_le p _)
      · rw [(hvTyD_LS_val p D j k hDj' hm hs (by simpa using hL)).1]
        have := eK_le p (j + 1 + k)
        exact start_of _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))

theorem tyK4D_hv (p : Pat) (D : ℕ → Bool) (j : ℕ) (hj : j ≤ 2047) (h : p.hv j = true) : tyK4D p D j = hvTyD p D j := by
  obtain ⟨hh, hz⟩ := hv_split p j h
  have h0 : ¬ j = 2048 := by omega
  have h0' : ¬ 2049 ≤ j := by omega
  have hz' : ¬ p.zero j = true := by simp [hz]
  unfold tyK4D
  rw [if_neg h0, if_neg h0', if_neg hz', if_pos hh]

/-- The type of a site that is not heavy: `B` (then the next site is not heavy), `Z`, or `BK` (then the next site is heavy). -/
theorem tyK4D_bg_val (p : Pat) (D : ℕ → Bool) (j : ℕ) (hj : j ≤ 2046) (h : p.hv j = false) :
    (tyK4D p D j).2.val = 0 ∧ (((tyK4D p D j).1.val = 0 ∧ p.hv (j + 1) = false) ∨ (tyK4D p D j).1.val = 1 ∨
      ((tyK4D p D j).1.val = 35 ∧ p.hv (j + 1) = true)) := by
  have h0 : ¬ j = 2048 := by omega
  have h0' : ¬ 2049 ≤ j := by omega
  have h7 : ¬ j = 2047 := by omega
  unfold tyK4D
  rw [if_neg h0, if_neg h0']
  by_cases hz : p.zero j = true
  · rw [if_pos hz]
    exact ⟨rfl, Or.inr (Or.inl rfl)⟩
  · have hz' : p.zero j = false := by simpa using hz
    have hh : ¬ p.hit j = true := by simp [hit_false_of p j h hz']
    rw [if_neg hz, if_neg hh]
    by_cases hv1 : p.hv (j + 1) = true
    · rw [if_pos hv1]
      exact ⟨rfl, Or.inr (Or.inr ⟨rfl, hv1⟩)⟩
    · rw [if_neg hv1, if_neg h7]
      exact ⟨rfl, Or.inl ⟨rfl, by simpa using hv1⟩⟩

theorem tyK4D_2047_val (p : Pat) (D : ℕ → Bool) (hq7 : p.hv 2047 = false) (hq8 : p.hv 2048 = false) :
    (tyK4D p D 2047).2.val = 0 ∧ ((tyK4D p D 2047).1.val = 1 ∨ (tyK4D p D 2047).1.val = 38) := by
  have h0 : ¬ (2047 : ℕ) = 2048 := by omega
  have h0' : ¬ (2049 : ℕ) ≤ 2047 := by omega
  unfold tyK4D
  rw [if_neg h0, if_neg h0']
  by_cases hz : p.zero 2047 = true
  · rw [if_pos hz]
    exact ⟨rfl, Or.inl rfl⟩
  · have hz' : p.zero 2047 = false := by simpa using hz
    have hh : ¬ p.hit 2047 = true := by simp [hit_false_of p 2047 hq7 hz']
    have hv8 : ¬ p.hv (2047 + 1) = true := by simpa using hq8
    rw [if_neg hz, if_neg hh, if_neg hv8, if_pos rfl]
    exact ⟨rfl, Or.inr rfl⟩

theorem tyK4D_2048 (p : Pat) (D : ℕ → Bool) : tyK4D p D 2048 = cbK4 := by
  unfold tyK4D; rw [if_pos rfl]

theorem tyK4D_2049 (p : Pat) (D : ℕ → Bool) : tyK4D p D 2049 = vbK4 := by
  have h0 : ¬ (2049 : ℕ) = 2048 := by omega
  unfold tyK4D; rw [if_neg h0, if_pos le_rfl]

/-- The validity of all types along the line. -/
theorem tyK4D_valid (p : Pat) (D : ℕ → Bool) (j : ℕ) :
    validK4 (tyK4D p D j).1.val (tyK4D p D j).2.val = true := by
  by_cases hv : p.hv j = true
  · by_cases hj : j ≤ 2047
    · rw [tyK4D_hv p D j hj hv]
      exact hvTyD_valid p D j
    · unfold tyK4D
      by_cases h8 : j = 2048
      · rw [if_pos h8]; decide
      · rw [if_neg h8, if_pos (by omega)]; decide
  · have hv' : p.hv j = false := by simpa using hv
    by_cases hj : j ≤ 2046
    · obtain ⟨a2, a1⟩ := tyK4D_bg_val p D j hj hv'
      rw [a2]
      rcases a1 with ⟨a1, _⟩ | a1 | ⟨a1, _⟩ <;> rw [a1] <;> decide
    · unfold tyK4D
      by_cases h8 : j = 2048
      · rw [if_pos h8]; decide
      · by_cases h9 : 2049 ≤ j
        · rw [if_neg h8, if_pos h9]; decide
        · have h7 : j = 2047 := by omega
          rw [if_neg h8, if_neg h9]
          by_cases hz : p.zero j = true
          · rw [if_pos hz]; decide
          · have hz' : p.zero j = false := by simpa using hz
            have hh : ¬ p.hit j = true := by simp [hit_false_of p j hv' hz']
            rw [if_neg hz, if_neg hh]
            by_cases hv1 : p.hv (j + 1) = true
            · rw [if_pos hv1]; decide
            · rw [if_neg hv1, if_pos h7]; decide

/-- The raw successor relation at an interior site. -/
theorem tyK4D_raw_int (p : Pat) (D : ℕ → Bool) (hD : DblOk p D) (j : ℕ) (hj : j ≤ 2045) :
    certScK4Raw (tyK4D p D j).1.val (tyK4D p D j).2.val (tyK4D p D (j + 1)).1.val (tyK4D p D (j + 1)).2.val = true := by
  by_cases hvj : p.hv j = true
  · rw [tyK4D_hv p D j (by omega) hvj]
    by_cases hDj : D j = true
    · by_cases hL : leftPair p D j = true
      · -- DL → MK
        obtain ⟨⟨_, h1⟩, h2⟩ := (leftPair_iff p D j).1 hL
        obtain ⟨a1, a2⟩ := hvTyD_DL_val p D j hL
        rw [a1, a2, tyK4D_hv p D (j + 1) (by omega) h1]
        have hD1 : D (j + 1) = false := by
          by_contra hc
          rcases hD.two j (j + 1) hDj (by simpa using hc) with h | h | h <;> omega
        have hm1 : midPair D (j + 1) = true :=
          (midPair_iff D (j + 1)).2 ⟨⟨by omega, by rw [Nat.add_sub_cancel]; exact hDj⟩, h2⟩
        obtain ⟨b1, b2⟩ := hvTyD_MK_val p D (j + 1) hD1 hm1
        rw [b1, b2]
        exact raw_DL_MK _ (eK_le p _)
      · have hL' : leftPair p D j = false := by simpa using hL
        obtain ⟨a1, a2⟩ := hvTyD_DS_val p D j hDj hL'
        rw [a1, a2]
        by_cases hv1 : p.hv (j + 1) = true
        · -- DS_e → K_(e-1)
          have hD2 : D (j + 2) = false := by
            by_contra hc
            have : leftPair p D j = true := (leftPair_iff p D j).2 ⟨⟨hDj, hv1⟩, by simpa using hc⟩
            rw [this] at hL'
            exact absurd hL' (by simp)
          have hD1 : D (j + 1) = false := by
            by_contra hc
            rcases hD.two j (j + 1) hDj (by simpa using hc) with h | h | h <;> omega
          have hm1 : midPair D (j + 1) = false := by
            by_contra hc
            obtain ⟨_, h3⟩ := (midPair_iff D (j + 1)).1 (by simpa using hc)
            rw [show j + 1 + 1 = j + 2 by omega] at h3
            rw [h3] at hD2
            exact absurd hD2 (by simp)
          have hs : scanD p D 8 (j + 1 + 1) = none := by
            rcases hs : scanD p D 8 (j + 1 + 1) with _ | k
            · rfl
            · exfalso
              obtain ⟨_, _, hDt, _⟩ := (scanD_spec p D 8 (j + 1 + 1) k).1 hs
              rcases hD.two j (j + 1 + 1 + k) hDj hDt with h | h | h
              · omega
              · have hk0 : k = 0 := by omega
                subst hk0
                rw [show j + 1 + 1 + 0 = j + 2 by omega] at hDt
                rw [hDt] at hD2
                exact absurd hD2 (by simp)
              · omega
          rw [tyK4D_hv p D (j + 1) (by omega) hv1]
          obtain ⟨b1, b2⟩ := hvTyD_K_val p D (j + 1) hD1 hm1 hs
          rw [b1, b2]
          have hne : eK p j ≠ 0 := by
            intro h
            rw [eK_eq_zero_iff p j hvj] at h
            rw [h] at hv1
            exact absurd hv1 (by simp)
          exact raw_DS_K _ _ hne (dnK4_eK p j hvj hv1)
        · -- DS_0 → background
          have hv1' : p.hv (j + 1) = false := by simpa using hv1
          have he : eK p j = 0 := (eK_eq_zero_iff p j hvj).2 hv1'
          obtain ⟨b2, b1⟩ := tyK4D_bg_val p D (j + 1) (by omega) hv1'
          rw [b2, he]
          rcases b1 with ⟨b1, _⟩ | b1 | ⟨b1, _⟩
          · rw [b1]; exact raw_bg _ _ (by simp) (by simp)
          · rw [b1]; exact raw_bg _ _ (by simp) (by simp)
          · rw [b1]; exact raw_bg _ _ (by simp) (by simp)
    · have hDj' : D j = false := by simpa using hDj
      by_cases hm : midPair D j = true
      · -- MK → DS
        obtain ⟨⟨hj1, hDm⟩, hDp⟩ := (midPair_iff D j).1 hm
        have hv1 := hD.hv (j + 1) hDp
        obtain ⟨a1, a2⟩ := hvTyD_MK_val p D j hDj' hm
        rw [a1, a2, tyK4D_hv p D (j + 1) (by omega) hv1]
        have hL1 : leftPair p D (j + 1) = false := by
          by_contra hc
          obtain ⟨_, h3⟩ := (leftPair_iff p D (j + 1)).1 (by simpa using hc)
          rcases hD.two (j - 1) (j + 1 + 2) hDm h3 with h | h | h <;> omega
        obtain ⟨b1, b2⟩ := hvTyD_DS_val p D (j + 1) hDp hL1
        rw [b1, b2]
        exact raw_MK_DS _ (eK_le p _)
      · have hm' : midPair D j = false := by simpa using hm
        rcases hs : scanD p D 8 (j + 1) with _ | k
        · -- K
          obtain ⟨a1, a2⟩ := hvTyD_K_val p D j hDj' hm' hs
          rw [a1, a2]
          by_cases hv1 : p.hv (j + 1) = true
          · rw [tyK4D_hv p D (j + 1) (by omega) hv1]
            have hD1 : D (j + 1) = false := by
              by_contra hc
              have : scanD p D 8 (j + 1) = some 0 := (scanD_spec p D 8 (j + 1) 0).2
                ⟨by omega, fun i hi => by
                  have : i = 0 := by omega
                  subst this
                  simpa using hv1, by simpa using hc, fun i hi => by omega⟩
              rw [this] at hs
              exact absurd hs (by simp)
            have hm1 : midPair D (j + 1) = false := by
              by_contra hc
              obtain ⟨⟨_, h2⟩, _⟩ := (midPair_iff D (j + 1)).1 (by simpa using hc)
              rw [Nat.add_sub_cancel] at h2
              rw [h2] at hDj'
              exact absurd hDj' (by simp)
            have hne : eK p j ≠ 0 := by
              intro h
              rw [eK_eq_zero_iff p j hvj] at h
              rw [h] at hv1
              exact absurd hv1 (by simp)
            rcases hs2 : scanD p D 8 (j + 1 + 1) with _ | k
            · -- K → K
              obtain ⟨b1, b2⟩ := hvTyD_K_val p D (j + 1) hD1 hm1 hs2
              rw [b1, b2]
              exact raw_K_K _ _ hne (dnK4_eK p j hvj hv1)
            · -- K → LL_d (8) / LS_d (8)
              obtain ⟨hk, hall, hDt, hfirst⟩ := (scanD_spec p D 8 (j + 1 + 1) k).1 hs2
              have hk7 : k = 7 := by
                by_contra hne7
                have : scanD p D 8 (j + 1) = some (k + 1) := (scanD_spec p D 8 (j + 1) (k + 1)).2 ⟨by omega, ?_, ?_, ?_⟩
                · rw [this] at hs
                  exact absurd hs (by simp)
                · intro i hi
                  rcases i with _ | i
                  · simpa using hv1
                  · have := hall i (by omega)
                    rw [show j + 1 + (i + 1) = j + 1 + 1 + i by omega]
                    exact this
                · rw [show j + 1 + (k + 1) = j + 1 + 1 + k by omega]
                  exact hDt
                · intro i hi
                  rcases i with _ | i
                  · simpa using hD1
                  · have := hfirst i (by omega)
                    rw [show j + 1 + (i + 1) = j + 1 + 1 + i by omega]
                    exact this
              subst hk7
              have hall9 : ∀ i, i ≤ 9 → p.hv (j + i) = true := by
                intro i hi
                rcases i with _ | i
                · simpa using hvj
                · rcases i with _ | i
                  · simpa using hv1
                  · have := hall i (by omega)
                    rw [show j + (i + 1 + 1) = j + 1 + 1 + i by omega]
                    exact this
              by_cases hL : leftPair p D (j + 1 + 1 + 7) = true
              · obtain ⟨b1, b2⟩ := hvTyD_LL_val p D (j + 1) 7 hD1 hm1 hs2 hL
                rw [b1, b2]
                obtain ⟨⟨_, h1⟩, h2⟩ := (leftPair_iff p D _).1 hL
                have hall11 : ∀ i, i ≤ 11 → p.hv (j + i) = true := by
                  intro i hi
                  rcases Nat.lt_or_ge i 10 with h | h
                  · exact hall9 i (by omega)
                  · rcases Nat.lt_or_ge i 11 with h' | h'
                    · have : i = 10 := by omega
                      subst this
                      rw [show j + 10 = j + 1 + 1 + 7 + 1 by omega]
                      exact h1
                    · have : i = 11 := by omega
                      subst this
                      rw [show j + 11 = j + 1 + 1 + 7 + 2 by omega]
                      exact hD.hv _ h2
                rw [eK_LL p j hall11, show j + 1 + 1 + 7 + 2 = j + 11 by omega, show min (7 + 1) 12 = 8 by rfl]
                exact raw_K_LL _ (eK_le p _)
              · have hL' : leftPair p D (j + 1 + 1 + 7) = false := by simpa using hL
                obtain ⟨b1, b2⟩ := hvTyD_LS_val p D (j + 1) 7 hD1 hm1 hs2 hL'
                rw [b1, b2]
                rw [eK_LS p j hall9, show j + 1 + 1 + 7 = j + 9 by omega, show min (7 + 1) 12 = 8 by rfl]
                exact raw_K_LS _ (eK_le p _)
          · -- K_0 → background
            have hv1' : p.hv (j + 1) = false := by simpa using hv1
            have he : eK p j = 0 := (eK_eq_zero_iff p j hvj).2 hv1'
            obtain ⟨b2, b1⟩ := tyK4D_bg_val p D (j + 1) (by omega) hv1'
            rw [b2, he]
            rcases b1 with ⟨b1, _⟩ | b1 | ⟨b1, _⟩
            · rw [b1]; exact raw_bg _ _ (by simp) (by simp)
            · rw [b1]; exact raw_bg _ _ (by simp) (by simp)
            · rw [b1]; exact raw_bg _ _ (by simp) (by simp)
        · -- LL_d (m) / LS_d (m)
          obtain ⟨hk, hall, hDt, hfirst⟩ := (scanD_spec p D 8 (j + 1) k).1 hs
          have hv1 : p.hv (j + 1) = true := by simpa using hall 0 (by omega)
          rw [tyK4D_hv p D (j + 1) (by omega) hv1]
          rcases k with _ | k
          · -- the doubled site is `j + 1`
            have hDt' : D (j + 1) = true := by simpa using hDt
            by_cases hL : leftPair p D (j + 1 + 0) = true
            · obtain ⟨a1, a2⟩ := hvTyD_LL_val p D j 0 hDj' hm' hs hL
              have hL1 : leftPair p D (j + 1) = true := by simpa using hL
              obtain ⟨b1, b2⟩ := hvTyD_DL_val p D (j + 1) hL1
              rw [a1, a2, b1, b2]
              rw [show j + 1 + 0 + 2 = j + 1 + 2 by omega, show min (0 + 1) 12 = 1 by rfl]
              exact raw_LL_DL _ (eK_le p _)
            · have hL' : leftPair p D (j + 1 + 0) = false := by simpa using hL
              obtain ⟨a1, a2⟩ := hvTyD_LS_val p D j 0 hDj' hm' hs hL'
              have hL1 : leftPair p D (j + 1) = false := by simpa using hL'
              obtain ⟨b1, b2⟩ := hvTyD_DS_val p D (j + 1) hDt' hL1
              rw [a1, a2, b1, b2]
              rw [show j + 1 + 0 = j + 1 by omega, show min (0 + 1) 12 = 1 by rfl]
              exact raw_LS_DS _ (eK_le p _)
          · -- the next site is at distance `k + 1` of the doubled site
            have hD1 : D (j + 1) = false := by simpa using hfirst 0 (by omega)
            have hm1 : midPair D (j + 1) = false := by
              by_contra hc
              obtain ⟨⟨_, h2⟩, _⟩ := (midPair_iff D (j + 1)).1 (by simpa using hc)
              rw [Nat.add_sub_cancel] at h2
              rw [h2] at hDj'
              exact absurd hDj' (by simp)
            have hs2 : scanD p D 8 (j + 1 + 1) = some k := (scanD_spec p D 8 (j + 1 + 1) k).2 ⟨by omega, ?_, ?_, ?_⟩
            rotate_left
            · intro i hi
              have := hall (i + 1) (by omega)
              rw [show j + 1 + (i + 1) = j + 1 + 1 + i by omega] at this
              exact this
            · have := hDt
              rw [show j + 1 + (k + 1) = j + 1 + 1 + k by omega] at this
              exact this
            · intro i hi
              have := hfirst (i + 1) (by omega)
              rw [show j + 1 + (i + 1) = j + 1 + 1 + i by omega] at this
              exact this
            have e : j + 1 + 1 + k = j + 1 + (k + 1) := by omega
            by_cases hL : leftPair p D (j + 1 + (k + 1)) = true
            · obtain ⟨a1, a2⟩ := hvTyD_LL_val p D j (k + 1) hDj' hm' hs hL
              obtain ⟨b1, b2⟩ := hvTyD_LL_val p D (j + 1) k hD1 hm1 hs2 (by rw [e]; exact hL)
              rw [a1, a2, b1, b2, e, show min (k + 1 + 1) 12 = k + 1 + 1 by omega, show min (k + 1) 12 = k + 1 by omega]
              exact raw_LL_step _ _ (eK_le p _) (by omega) (by omega)
            · have hL' : leftPair p D (j + 1 + (k + 1)) = false := by simpa using hL
              obtain ⟨a1, a2⟩ := hvTyD_LS_val p D j (k + 1) hDj' hm' hs hL'
              obtain ⟨b1, b2⟩ := hvTyD_LS_val p D (j + 1) k hD1 hm1 hs2 (by rw [e]; exact hL')
              rw [a1, a2, b1, b2, e, show min (k + 1 + 1) 12 = k + 1 + 1 by omega, show min (k + 1) 12 = k + 1 by omega]
              exact raw_LS_step _ _ (eK_le p _) (by omega) (by omega)
  · -- `j` is not heavy
    have hvj' : p.hv j = false := by simpa using hvj
    obtain ⟨a2, a1⟩ := tyK4D_bg_val p D j (by omega) hvj'
    rw [a2]
    by_cases hv1 : p.hv (j + 1) = true
    · rw [tyK4D_hv p D (j + 1) (by omega) hv1]
      have hDj : D j = false := by
        by_contra hc
        have := hD.hv j (by simpa using hc)
        rw [this] at hvj'
        exact absurd hvj' (by simp)
      have hm1 : midPair D (j + 1) = false := by
        by_contra hc
        obtain ⟨⟨_, h2⟩, _⟩ := (midPair_iff D (j + 1)).1 (by simpa using hc)
        rw [Nat.add_sub_cancel] at h2
        rw [h2] at hDj
        exact absurd hDj (by simp)
      have hst := hvTyD_start p D (j + 1) hm1
      rcases a1 with ⟨_, hb⟩ | a1 | ⟨a1, _⟩
      · rw [hb] at hv1; exact absurd hv1 (by simp)
      · rw [a1]; exact raw_start _ _ _ (Or.inl rfl) hst
      · rw [a1]; exact raw_start _ _ _ (Or.inr rfl) hst
    · have hv1' : p.hv (j + 1) = false := by simpa using hv1
      obtain ⟨b2, b1⟩ := tyK4D_bg_val p D (j + 1) (by omega) hv1'
      rw [b2]
      have hk2 : (tyK4D p D (j + 1)).1.val = 0 ∨ (tyK4D p D (j + 1)).1.val = 1 ∨ (tyK4D p D (j + 1)).1.val = 35 ∨
          (tyK4D p D (j + 1)).1.val = 38 := by
        rcases b1 with ⟨b1, _⟩ | b1 | ⟨b1, _⟩
        · exact Or.inl b1
        · exact Or.inr (Or.inl b1)
        · exact Or.inr (Or.inr (Or.inl b1))
      rcases a1 with ⟨a1, _⟩ | a1 | ⟨_, hb⟩
      · rw [a1]; exact raw_bg _ _ (Or.inl rfl) hk2
      · rw [a1]; exact raw_bg _ _ (Or.inr (Or.inl rfl)) hk2
      · rw [hb] at hv1'; exact absurd hv1' (by simp)

/-- The raw successor relation at the last three sites. -/
theorem tyK4D_raw_end (p : Pat) (D : ℕ → Bool) (hD : DblOk p D) (hq7 : p.hv 2047 = false) (hq8 : p.hv 2048 = false)
    (j : ℕ) (hj1 : 2046 ≤ j) (hj2 : j ≤ 2048) :
    certScK4Raw (tyK4D p D j).1.val (tyK4D p D j).2.val (tyK4D p D (j + 1)).1.val (tyK4D p D (j + 1)).2.val = true := by
  rcases Nat.lt_or_ge j 2047 with h6 | h6
  · have hj : j = 2046 := by omega
    subst hj
    obtain ⟨b2, b1⟩ := tyK4D_2047_val p D hq7 hq8
    rw [show (2046 : ℕ) + 1 = 2047 by rfl, b2]
    have hk2 : (tyK4D p D 2047).1.val = 0 ∨ (tyK4D p D 2047).1.val = 1 ∨ (tyK4D p D 2047).1.val = 35 ∨
        (tyK4D p D 2047).1.val = 38 := by
      rcases b1 with b1 | b1
      · exact Or.inr (Or.inl b1)
      · exact Or.inr (Or.inr (Or.inr b1))
    by_cases hv6 : p.hv 2046 = true
    · rw [tyK4D_hv p D 2046 (by omega) hv6]
      have he : eK p 2046 = 0 := (eK_eq_zero_iff p 2046 hv6).2 hq7
      by_cases hD6 : D 2046 = true
      · have hL : leftPair p D 2046 = false := by
          by_contra hc
          obtain ⟨⟨_, h1⟩, _⟩ := (leftPair_iff p D 2046).1 (by simpa using hc)
          rw [show (2046 : ℕ) + 1 = 2047 by rfl, hq7] at h1
          exact absurd h1 (by simp)
        obtain ⟨a1, a2⟩ := hvTyD_DS_val p D 2046 hD6 hL
        rw [a1, a2, he]
        exact raw_bg _ _ (by simp) hk2
      · have hD6' : D 2046 = false := by simpa using hD6
        have hm : midPair D 2046 = false := by
          by_contra hc
          obtain ⟨_, h3⟩ := (midPair_iff D 2046).1 (by simpa using hc)
          have := hD.hv _ h3
          rw [show (2046 : ℕ) + 1 = 2047 by rfl, hq7] at this
          exact absurd this (by simp)
        have hs : scanD p D 8 (2046 + 1) = none := by
          rcases hs : scanD p D 8 (2046 + 1) with _ | k
          · rfl
          · exfalso
            obtain ⟨_, hall, _, _⟩ := (scanD_spec p D 8 (2046 + 1) k).1 hs
            have := hall 0 (by omega)
            rw [show (2046 : ℕ) + 1 + 0 = 2047 by rfl, hq7] at this
            exact absurd this (by simp)
        obtain ⟨a1, a2⟩ := hvTyD_K_val p D 2046 hD6' hm hs
        rw [a1, a2, he]
        exact raw_bg _ _ (by simp) hk2
    · have hv6' : p.hv 2046 = false := by simpa using hv6
      obtain ⟨a2, a1⟩ := tyK4D_bg_val p D 2046 le_rfl hv6'
      rw [a2]
      rcases a1 with ⟨a1, _⟩ | a1 | ⟨_, hb⟩
      · rw [a1]; exact raw_bg _ _ (by simp) hk2
      · rw [a1]; exact raw_bg _ _ (by simp) hk2
      · rw [show (2046 : ℕ) + 1 = 2047 by rfl, hq7] at hb; exact absurd hb (by simp)
  · rcases Nat.lt_or_ge j 2048 with h7 | h7
    · have hj : j = 2047 := by omega
      subst hj
      obtain ⟨a2, a1⟩ := tyK4D_2047_val p D hq7 hq8
      rw [show (2047 : ℕ) + 1 = 2048 by rfl, tyK4D_2048, a2]
      rcases a1 with a1 | a1
      · rw [a1]; exact raw_Z_CB
      · rw [a1]; exact raw_Bp_CB
    · have hj : j = 2048 := by omega
      subst hj
      rw [show (2048 : ℕ) + 1 = 2049 by rfl, tyK4D_2048, tyK4D_2049]
      exact raw_CB_VB

/-- The successor relation holds along the typed line with doubled sites, for a quiet cut. -/
theorem tyK4D_sc (p : Pat) (D : ℕ → Bool) (hD : DblOk p D) (hq7 : p.hv 2047 = false) (hq8 : p.hv 2048 = false) :
    ∀ j, j ≤ 2048 →
      certScK4 (tyK4D p D j).1.val (tyK4D p D j).2.val (tyK4D p D (j + 1)).1.val (tyK4D p D (j + 1)).2.val = true := by
  intro j hj
  have hv1 := tyK4D_valid p D j
  have hv2 := tyK4D_valid p D (j + 1)
  simp only [certScK4, hv1, hv2, Bool.true_and]
  rcases Nat.lt_or_ge j 2046 with h | h
  · exact tyK4D_raw_int p D hD j (by omega)
  · exact tyK4D_raw_end p D hD hq7 hq8 j h hj

#print axioms tyK4D_sc

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
