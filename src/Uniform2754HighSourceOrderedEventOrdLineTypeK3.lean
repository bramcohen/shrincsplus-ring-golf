import Uniform2754HighSourceOrderedEventOrdCertTableK3
/-!
Geometric typing of a line for the K3 certificate table, stage 1: no doubled sites (danieljperry-c1).  Additive, new
names.  No `sorry`.  No blanket Mathlib import.  Imports OrdCertTableK3 (amine, branch bramcohen/amine-s1-OrdCertTableK3).

A line pattern `Pat` records which sites of the line (chain values `c + j`, `j = 0 .. 2048`) are heavy (`hit`: a kid
of the current slice or a root kid) and which are zeroed window sites (`zero`).  `hrCap` counts consecutive heavy
non-zeroed sites with fuel, `eK p j` is the depth of a heavy site (further heavy sites to its right, capped at `12`),
and `tyK3 p j` is the site type: `CB` at `2048`, `VB` beyond, else `Z` (zeroed), `K (eK)` (heavy), `BK` (background
left of a heavy site), `Bp` (the background site `2047` before the cut), or `B`.

`tyK3_sc` : when the cut is quiet (sites `2047`, `2048` not heavy), every consecutive pair of types of the line
satisfies the successor relation `certScK3` of OrdCertTableK3.  Together with `CertTriK3` this is the geometric input
(G) of the table certificate: `triK3_ok10/16` then give the site clauses along the whole line, and
`cutB_le_cert_small` (OrdCutSmall) with `okCbK3` the bound on `cutB` by `Pf (f o tyK3)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### Line patterns and the typing function (stage 1: no doubled sites) -/

/-- A line pattern: `hit j` says the site `j` of the line (chain value `c + j`) is heavy (a kid of the current slice or
a root kid, activity at most `a_K`), `zero j` that it is a window site zeroed in a form (b) term (activity `0`). -/
structure Pat where
  hit : ℕ → Bool
  zero : ℕ → Bool

/-- Heavy and not zeroed: the sites that carry the kid activity in the gas. -/
def Pat.hv (p : Pat) (j : ℕ) : Bool := p.hit j && !p.zero j

/-- The number of consecutive heavy sites from `j` on, counted with fuel `n`. -/
def hrCap (p : Pat) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, j => if p.hv j then 1 + hrCap p n (j + 1) else 0

theorem hrCap_le (p : Pat) : ∀ n j, hrCap p n j ≤ n := by
  intro n
  induction n with
  | zero => intro j; simp [hrCap]
  | succ n ih =>
    intro j
    simp only [hrCap]
    split_ifs
    · have := ih (j + 1); omega
    · omega

theorem hrCap_of_hv (p : Pat) (n j : ℕ) (h : p.hv j = true) : hrCap p (n + 1) j = 1 + hrCap p n (j + 1) := by
  simp [hrCap, h]

theorem hrCap_of_not_hv (p : Pat) (n j : ℕ) (h : p.hv j = false) : hrCap p n j = 0 := by
  cases n with
  | zero => rfl
  | succ n => simp [hrCap, h]

theorem hrCap_pos_iff (p : Pat) (n j : ℕ) : 0 < hrCap p (n + 1) j ↔ p.hv j = true := by
  constructor
  · intro h
    by_contra hc
    rw [hrCap_of_not_hv p _ j (by simpa using hc)] at h
    exact lt_irrefl _ h
  · intro h
    rw [hrCap_of_hv p n j h]
    omega

/-- Adding fuel does not change a count that is below the fuel. -/
theorem hrCap_succ_of_lt (p : Pat) : ∀ n j, hrCap p n j < n → hrCap p (n + 1) j = hrCap p n j := by
  intro n
  induction n with
  | zero => intro j h; simp at h
  | succ n ih =>
    intro j h
    by_cases hj : p.hv j = true
    · rw [hrCap_of_hv p _ j hj] at h ⊢
      rw [hrCap_of_hv p _ _ hj, ih (j + 1) (by omega)]
    · have hj' : p.hv j = false := by simpa using hj
      rw [hrCap_of_not_hv p _ j hj', hrCap_of_not_hv p _ j hj']

theorem hrCap_succ_le (p : Pat) (n j : ℕ) : hrCap p (n + 1) j ≤ hrCap p n j + 1 := by
  rcases Nat.lt_or_ge (hrCap p n j) n with h | h
  · rw [hrCap_succ_of_lt p n j h]; omega
  · have := hrCap_le p (n + 1) j
    have := hrCap_le p n j
    omega

theorem hrCap_le_succ (p : Pat) (n j : ℕ) : hrCap p n j ≤ hrCap p (n + 1) j := by
  rcases Nat.lt_or_ge (hrCap p n j) n with h | h
  · rw [hrCap_succ_of_lt p n j h]
  · have h1 := hrCap_le p n j
    have h2 : hrCap p n j = n := le_antisymm h1 h
    -- all n sites from j are heavy, so the count with fuel n + 1 is at least n
    have : ∀ m j, hrCap p m j = m → m ≤ hrCap p (m + 1) j := by
      intro m
      induction m with
      | zero => intro j _; omega
      | succ m ih =>
        intro j hm
        have hj : p.hv j = true := by
          by_contra hc
          rw [hrCap_of_not_hv p _ j (by simpa using hc)] at hm
          omega
        rw [hrCap_of_hv p _ j hj] at hm ⊢
        have := ih (j + 1) (by omega)
        omega
    have := this n j h2
    omega

/-- The depth of a heavy site: the number of further heavy sites to its right, capped at `12`. -/
def eK (p : Pat) (j : ℕ) : ℕ := hrCap p 13 j - 1

theorem eK_le (p : Pat) (j : ℕ) : eK p j ≤ 12 := by
  unfold eK
  have := hrCap_le p 13 j
  omega

/-- The type of the site `j` of the line: the cut `CB` at `2048`, the virtual `VB` beyond, else a zeroed site `Z`, a
heavy site `K` at its depth, a background site left of a heavy site `BK`, the site before the cut `Bp`, or `B`. -/
def tyK3 (p : Pat) (j : ℕ) : TyK3 :=
  if j = 2048 then cbK3
  else if 2049 ≤ j then vbK3
  else if p.zero j then ((1 : Fin 40), (0 : Fin 13))
  else if p.hit j then ((2 : Fin 40), ⟨eK p j, by have := eK_le p j; omega⟩)
  else if p.hv (j + 1) then ((35 : Fin 40), (0 : Fin 13))
  else if j = 2047 then ((38 : Fin 40), (0 : Fin 13))
  else ((0 : Fin 40), (0 : Fin 13))

/-- The successor relation holds along the typed line, for a pattern whose cut is quiet (`2047`, `2048` not heavy). -/
theorem tyK3_sc (p : Pat) (hq7 : p.hv 2047 = false) (hq8 : p.hv 2048 = false) :
    ∀ j, j ≤ 2048 → certScK3 (tyK3 p j).1.val (tyK3 p j).2.val (tyK3 p (j + 1)).1.val (tyK3 p (j + 1)).2.val = true := by
  intro j hj
  rcases Nat.lt_or_ge j 2046 with hlt | hge
  · -- an interior site followed by an interior site, neither the site before the cut
    have hj1 : j + 1 ≠ 2048 := by omega
    have hj1' : ¬ 2049 ≤ j + 1 := by omega
    have hj0 : j ≠ 2048 := by omega
    have hj0' : ¬ 2049 ≤ j := by omega
    have hjne : j ≠ 2047 := by omega
    have hjne1 : j + 1 ≠ 2047 := by omega
    simp only [tyK3, hj0, hj0', hj1, hj1', hjne, hjne1, if_false]
    by_cases hz : p.zero j = true
    · simp only [hz, if_true]
      by_cases hz1 : p.zero (j + 1) = true
      · simp [hz1, certScK3, validK3, certScK3Raw]
      · have hz1' : p.zero (j + 1) = false := by simpa using hz1
        by_cases hh1 : p.hit (j + 1) = true
        · simp [hz1', hh1, certScK3, validK3, certScK3Raw, startK3]
          have := eK_le p (j + 1); omega
        · have hh1' : p.hit (j + 1) = false := by simpa using hh1
          by_cases hv2 : p.hv (j + 2) = true
          · simp [hz1', hh1', hv2, certScK3, validK3, certScK3Raw, startK3]
          · have hv2' : p.hv (j + 2) = false := by simpa using hv2
            simp [hz1', hh1', hv2', certScK3, validK3, certScK3Raw]
    · have hz' : p.zero j = false := by simpa using hz
      simp only [hz', Bool.false_eq_true, if_false]
      by_cases hh : p.hit j = true
      · simp only [hh, if_true]
        have hvj : p.hv j = true := by simp [Pat.hv, hh, hz']
        have e1' : hrCap p 13 j = 1 + hrCap p 12 (j + 1) := hrCap_of_hv p 12 j hvj
        have hb13j := hrCap_le p 13 j
        by_cases hv1 : p.hv (j + 1) = true
        · have hz1 : p.zero (j + 1) = false := by simp [Pat.hv] at hv1; exact hv1.2
          have hh1 : p.hit (j + 1) = true := by simp [Pat.hv] at hv1; exact hv1.1
          simp only [hz1, Bool.false_eq_true, if_false, hh1, if_true]
          have hpos : 1 ≤ hrCap p 12 (j + 1) := (hrCap_pos_iff p 11 (j + 1)).2 hv1
          have hb13 := hrCap_le p 13 (j + 1)
          have hb12 := hrCap_le p 12 (j + 1)
          have hb' : hrCap p 12 (j + 1) ≤ hrCap p 13 (j + 1) := hrCap_le_succ p 12 (j + 1)
          rcases Nat.lt_or_ge (hrCap p 12 (j + 1)) 12 with hl | hg
          · have e2 : hrCap p 13 (j + 1) = hrCap p 12 (j + 1) := hrCap_succ_of_lt p 12 (j + 1) hl
            simp [certScK3, validK3, certScK3Raw, dnK3, eK, e1', e2]
            split_ifs <;> omega
          · have h12 : hrCap p 12 (j + 1) = 12 := le_antisymm hb12 hg
            simp [certScK3, validK3, certScK3Raw, dnK3, eK, e1', h12]
            omega
        · have hv1' : p.hv (j + 1) = false := by simpa using hv1
          have e0 : eK p j = 0 := by
            unfold eK; rw [e1', hrCap_of_not_hv p 12 (j + 1) hv1']
          by_cases hz1 : p.zero (j + 1) = true
          · simp [hz1, certScK3, validK3, certScK3Raw, e0]
          · have hz1' : p.zero (j + 1) = false := by simpa using hz1
            have hh1 : p.hit (j + 1) = false := by
              by_contra hc
              have : p.hv (j + 1) = true := by simp [Pat.hv, hz1']; simpa using hc
              rw [this] at hv1'; exact Bool.noConfusion hv1'
            by_cases hv2 : p.hv (j + 2) = true
            · simp [hz1', hh1, hv2, certScK3, validK3, certScK3Raw, e0]
            · have hv2' : p.hv (j + 2) = false := by simpa using hv2
              simp [hz1', hh1, hv2', certScK3, validK3, certScK3Raw, e0]
      · have hh' : p.hit j = false := by simpa using hh
        simp only [hh', Bool.false_eq_true, if_false]
        by_cases hv1 : p.hv (j + 1) = true
        · have hz1 : p.zero (j + 1) = false := by simp [Pat.hv] at hv1; exact hv1.2
          have hh1 : p.hit (j + 1) = true := by simp [Pat.hv] at hv1; exact hv1.1
          simp [hv1, hz1, hh1, certScK3, validK3, certScK3Raw, startK3]
          have := eK_le p (j + 1); omega
        · have hv1' : p.hv (j + 1) = false := by simpa using hv1
          simp only [hv1', Bool.false_eq_true, if_false]
          by_cases hz1 : p.zero (j + 1) = true
          · simp [hz1, certScK3, validK3, certScK3Raw]
          · have hz1' : p.zero (j + 1) = false := by simpa using hz1
            have hh1 : p.hit (j + 1) = false := by
              by_contra hc
              have : p.hv (j + 1) = true := by simp [Pat.hv, hz1']; simpa using hc
              rw [this] at hv1'; exact Bool.noConfusion hv1'
            by_cases hv2 : p.hv (j + 2) = true
            · simp [hz1', hh1, hv2, certScK3, validK3, certScK3Raw]
            · have hv2' : p.hv (j + 2) = false := by simpa using hv2
              simp [hz1', hh1, hv2', certScK3, validK3, certScK3Raw]
  · -- j = 2046, 2047 or 2048
    have hh7 : p.hit 2047 = true → p.zero 2047 = true := by
      intro h
      simp [Pat.hv, h] at hq7
      exact hq7
    rcases Nat.lt_or_ge j 2047 with h6 | h7
    · have hj : j = 2046 := by omega
      subst hj
      simp only [tyK3, show (2046 : ℕ) ≠ 2048 by omega, show ¬ (2049 ≤ 2046) by omega,
        show (2046 + 1 : ℕ) ≠ 2048 by omega, show ¬ (2049 ≤ 2046 + 1) by omega, show (2046 : ℕ) ≠ 2047 by omega,
        show (2046 + 1 : ℕ) = 2047 by rfl, if_false, if_true, hq8, Bool.false_eq_true]
      by_cases hz6 : p.zero 2046 = true
      · simp only [hz6, if_true]
        by_cases hz7 : p.zero 2047 = true
        · simp [hz7, certScK3, validK3, certScK3Raw]
        · have hz7' : p.zero 2047 = false := by simpa using hz7
          have hh7' : p.hit 2047 = false := by
            by_contra hc
            exact hz7 (hh7 (by simpa using hc))
          simp [hz7', hh7', certScK3, validK3, certScK3Raw]
      · have hz6' : p.zero 2046 = false := by simpa using hz6
        simp only [hz6', Bool.false_eq_true, if_false]
        by_cases hh6 : p.hit 2046 = true
        · have hv6 : p.hv 2046 = true := by simp [Pat.hv, hh6, hz6']
          have e0 : eK p 2046 = 0 := by
            unfold eK; rw [hrCap_of_hv p 12 2046 hv6, hrCap_of_not_hv p 12 2047 hq7]
          simp only [hh6, if_true, hq7, Bool.false_eq_true, if_false]
          by_cases hz7 : p.zero 2047 = true
          · simp [hz7, certScK3, validK3, certScK3Raw, e0]
          · have hz7' : p.zero 2047 = false := by simpa using hz7
            have hh7' : p.hit 2047 = false := by
              by_contra hc
              exact hz7 (hh7 (by simpa using hc))
            simp [hz7', hh7', certScK3, validK3, certScK3Raw, e0]
        · have hh6' : p.hit 2046 = false := by simpa using hh6
          simp only [hh6', hq7, Bool.false_eq_true, if_false]
          by_cases hz7 : p.zero 2047 = true
          · simp [hz7, certScK3, validK3, certScK3Raw]
          · have hz7' : p.zero 2047 = false := by simpa using hz7
            have hh7' : p.hit 2047 = false := by
              by_contra hc
              exact hz7 (hh7 (by simpa using hc))
            simp [hz7', hh7', certScK3, validK3, certScK3Raw]
    · rcases Nat.lt_or_ge j 2048 with h7' | h8
      · have hj : j = 2047 := by omega
        subst hj
        simp only [tyK3, show (2047 : ℕ) ≠ 2048 by omega, show ¬ (2049 ≤ 2047) by omega,
          show (2047 + 1 : ℕ) = 2048 by rfl, if_true, if_false, hq8, Bool.false_eq_true]
        by_cases hz7 : p.zero 2047 = true
        · simp [hz7, cbK3, certScK3, validK3, certScK3Raw]
        · have hz7' : p.zero 2047 = false := by simpa using hz7
          have hh7' : p.hit 2047 = false := by
            by_contra hc
            exact hz7 (hh7 (by simpa using hc))
          simp [hz7', hh7', cbK3, certScK3, validK3, certScK3Raw]
      · have hj : j = 2048 := by omega
        subst hj
        simp [tyK3, cbK3, vbK3, certScK3, validK3, certScK3Raw]

#print axioms tyK3_sc

#print axioms hrCap_le
#print axioms hrCap_of_hv
#print axioms hrCap_pos_iff
#print axioms hrCap_succ_of_lt
#print axioms hrCap_le_succ
#print axioms eK_le

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
