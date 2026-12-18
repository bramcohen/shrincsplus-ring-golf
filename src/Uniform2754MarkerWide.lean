import Uniform2754ChainOrderedProofMarker
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 20000
set_option linter.constructorNameAsVariable false
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover

variable {k : Fin 3} {r : Ticket} {g : List Tile} {j n : ℕ}

/-- A helper used to split an endpoint value `a*m + b` with `b < m` into its two parts. -/
theorem splitAdd {a1 a2 b1 b2 m : ℕ} (h1 : b1 < m) (h2 : b2 < m)
    (e : a1 * m + b1 = a2 * m + b2) : a1 = a2 ∧ b1 = b2 := by
  rcases Nat.lt_trichotomy a1 a2 with h | h | h
  · exfalso
    have : a1 * m + m ≤ a2 * m := by
      calc a1 * m + m = (a1 + 1) * m := by ring
        _ ≤ a2 * m := by exact Nat.mul_le_mul_right m (by omega)
    omega
  · subst h; exact ⟨rfl, by omega⟩
  · exfalso
    have : a2 * m + m ≤ a1 * m := by
      calc a2 * m + m = (a2 + 1) * m := by ring
        _ ≤ a1 * m := by exact Nat.mul_le_mul_right m (by omega)
    omega

/-- The unconditional width-aware point bound.  A helper's start site is one of only
`Event.width k` owners, so the chance it is at a fixed site `s` after `t` steps is at
most `⌈width·2^t⌉ / (width·2^t)`.  This is stated against the same probability object
that `pointAfter` uses, so it plugs in directly where `pointAfter` would. -/
theorem pointWide (k : Fin 3) {t : ℕ} (ht : t ≤ 46) (s : Site) :
    probability (fun y : Ticket => (Event.path k y).site t = s) ≤
      (ceiling (Event.width k * 2 ^ t) : ℚ) / ((Event.width k * 2 ^ t : ℕ) : ℚ) := by
  have hwpos : 0 < Event.width k := (Event.limits k).1
  obtain ⟨v, hv⟩ := (show Event.width k ∣ 64 by rw [Event.width]; fin_cases k <;> decide)
  have hqb : ∀ x : Ticket, x.1.1.val / Event.width k < v := by
    intro x
    rw [Nat.div_lt_iff_lt_mul hwpos]
    have h64 : v * Event.width k = 64 := by rw [mul_comm, ← hv]
    have := x.1.1.isLt
    omega
  have hhb : ∀ x : Ticket, x.1.2.val / 2 ^ t < 2 ^ (46 - t) := by
    intro x
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc x.1.2.val < 2 ^ 46 := x.1.2.isLt
      _ = 2 ^ (46 - t) * 2 ^ t := by rw [← pow_add, Nat.sub_add_cancel ht]
  have hinj : (univ.filter (fun y : Ticket => (Event.path k y).site t = s)).card
      ≤ (Reentry.band 0 (Event.width k * 2 ^ t) s.val).card
        * (v * 2 ^ (46 - t) * Fintype.card _root_.Alias29.Digest.Ranks) := by
    calc (univ.filter (fun y : Ticket => (Event.path k y).site t = s)).card
        ≤ ((Reentry.band 0 (Event.width k * 2 ^ t) s.val) ×ˢ
            (univ : Finset (Fin v × Fin (2 ^ (46 - t)) × _root_.Alias29.Digest.Ranks))).card := by
          refine Finset.card_le_card_of_injOn
            (fun x : Ticket =>
              ((x.1.1.val % Event.width k) * 2 ^ t + Reentry.encode t (read (Event.path k x) 0 t),
                ((⟨x.1.1.val / Event.width k, hqb x⟩ : Fin v),
                  (⟨x.1.2.val / 2 ^ t, hhb x⟩ : Fin (2 ^ (46 - t))), x.2))) ?_ ?_
          · intro x hx
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rw [Finset.mem_coe, Finset.mem_product]
            refine ⟨?_, Finset.mem_univ _⟩
            simp only [Reentry.band, Finset.mem_filter, Finset.mem_Ico]
            refine ⟨⟨Nat.zero_le _, ?_⟩, ?_⟩
            · have hlt := flatten_lt (n := t) (Nat.mod_lt x.1.1.val hwpos)
                (read (Event.path k x) 0 t)
              omega
            · have hp := position (Event.path k x) 0 t
              rw [Nat.zero_add] at hp
              rw [show ((Event.path k x).site 0).val = x.1.1.val % Event.width k from rfl, hx] at hp
              exact hp.symm
          · intro x hx y hy hfeq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
            simp only [Prod.mk.injEq, Fin.mk.injEq] at hfeq
            obtain ⟨hval, hq, hh, hr⟩ := hfeq
            obtain ⟨hres, henc⟩ := splitAdd (Reentry.small t _) (Reentry.small t _) hval
            have h11 : x.1.1 = y.1.1 := by
              apply Fin.ext
              have ex := Nat.div_add_mod x.1.1.val (Event.width k)
              have ey := Nat.div_add_mod y.1.1.val (Event.width k)
              rw [hq, hres] at ex
              omega
            have hreadeq : read (Event.path k x) 0 t = read (Event.path k y) 0 t :=
              faithful t henc
            have h12 : x.1.2 = y.1.2 := by
              apply Fin.ext
              apply Nat.eq_of_testBit_eq
              intro i
              rcases lt_or_ge i t with hi | hi
              · have hb : Event.turn x (0 + i) = Event.turn y (0 + i) :=
                  congrFun hreadeq ⟨i, hi⟩
                rw [Nat.zero_add] at hb
                rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
                simpa [Event.turn] using hb
              · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
                have hx2 : x.1.2.val / 2 ^ i = x.1.2.val / 2 ^ t / 2 ^ (i - t) := by
                  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hi]
                have hy2 : y.1.2.val / 2 ^ i = y.1.2.val / 2 ^ t / 2 ^ (i - t) := by
                  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hi]
                rw [hx2, hy2, hh]
            have e1 : x.1 = y.1 := Prod.ext h11 h12
            exact Prod.ext e1 hr
      _ = (Reentry.band 0 (Event.width k * 2 ^ t) s.val).card
            * (v * 2 ^ (46 - t) * Fintype.card _root_.Alias29.Digest.Ranks) := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin]
          ring
  have hband : (Reentry.band 0 (Event.width k * 2 ^ t) s.val).card ≤ ceiling (Event.width k * 2 ^ t) :=
    Reentry.bandMax 0 (Event.width k * 2 ^ t) s.val
  have hNK : (univ.filter (fun y : Ticket => (Event.path k y).site t = s)).card
      ≤ ceiling (Event.width k * 2 ^ t)
        * (v * 2 ^ (46 - t) * Fintype.card _root_.Alias29.Digest.Ranks) :=
    le_trans hinj (Nat.mul_le_mul_right _ hband)
  have hC : Fintype.card Ticket
      = Event.width k * 2 ^ t * (v * 2 ^ (46 - t) * Fintype.card _root_.Alias29.Digest.Ranks) := by
    have hcardT : Fintype.card Ticket = 64 * 2 ^ 46 * Fintype.card _root_.Alias29.Digest.Ranks := by
      show Fintype.card ((Fin 64 × Fin (2 ^ 46)) × _root_.Alias29.Digest.Ranks) = _
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [hcardT]
    have e2 : 2 ^ t * 2 ^ (46 - t) = 2 ^ 46 := by rw [← pow_add, Nat.add_sub_cancel' ht]
    calc 64 * 2 ^ 46 * Fintype.card _root_.Alias29.Digest.Ranks
        = Event.width k * v * (2 ^ t * 2 ^ (46 - t)) * Fintype.card _root_.Alias29.Digest.Ranks := by
          rw [e2, ← hv]
      _ = Event.width k * 2 ^ t
            * (v * 2 ^ (46 - t) * Fintype.card _root_.Alias29.Digest.Ranks) := by ring
  have hcount : (univ.filter (fun y : Ticket => (Event.path k y).site t = s)).card
      * (Event.width k * 2 ^ t) ≤ ceiling (Event.width k * 2 ^ t) * Fintype.card Ticket := by
    calc (univ.filter (fun y : Ticket => (Event.path k y).site t = s)).card
          * (Event.width k * 2 ^ t)
        ≤ (ceiling (Event.width k * 2 ^ t)
            * (v * 2 ^ (46 - t) * Fintype.card _root_.Alias29.Digest.Ranks))
            * (Event.width k * 2 ^ t) := Nat.mul_le_mul_right _ hNK
      _ = ceiling (Event.width k * 2 ^ t)
            * (Event.width k * 2 ^ t
              * (v * 2 ^ (46 - t) * Fintype.card _root_.Alias29.Digest.Ranks)) := by ring
      _ = ceiling (Event.width k * 2 ^ t) * Fintype.card Ticket := by rw [hC]
  have hnum : (∑ a : Ticket, Masks.ind ((Event.path k a).site t = s))
      = ((univ.filter (fun y : Ticket => (Event.path k y).site t = s)).card : ℚ) := by
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl (fun a _ => by simp [Masks.ind])
  have hprob : probability (fun y : Ticket => (Event.path k y).site t = s)
      = ((univ.filter (fun y : Ticket => (Event.path k y).site t = s)).card : ℚ)
        / (Fintype.card Ticket) := by
    rw [probability, avg, hnum]
  have hCpos : (0 : ℚ) < Fintype.card Ticket := by exact_mod_cast Fintype.card_pos
  have hLpos : (0 : ℚ) < ((Event.width k * 2 ^ t : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos hwpos (by positivity)
  rw [hprob, div_le_iff₀ hCpos, div_mul_eq_mul_div, le_div_iff₀ hLpos,
    ← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr hcount

/-- `width k * 2^m = 2^(4+k+m)` since `width k = 16·2^k = 2^(4+k)`. -/
theorem widthPow (k : Fin 3) (m : ℕ) : Event.width k * 2 ^ m = 2 ^ (4 + k.val + m) := by
  rw [Event.width, show (16 : ℕ) = 2 ^ 4 from rfl, mul_assoc, ← pow_add, ← pow_add, Nat.add_assoc]

/-- Width-aware fee for a single marker.  This is `markerFee` with the date bound
`11 ≤ j+1+z.1` replaced by the (weaker, always available under the floor) exponent
bound `11 ≤ 4 + k + (j+1+z.1)`, i.e. `width·2^(j+1+z.1) ≥ 2^11`. -/
theorem markerFeeWide (k : Fin 3) (r : Ticket) (z : Tile)
    (lo : 11 ≤ 4 + k.val + (j + 1 + z.1)) (hi : j + 1 + z.1 ≤ 46) :
    probability (Reentry.Uniform2754.HighSource.occupied k r j z) ≤ 1 / 2048 := by
  by_cases a : ∃ x, Reentry.Uniform2754.HighSource.occupied k r j z x
  · obtain ⟨x, hx⟩ := a
    have q := pointWide k hi ((Event.path k x).site (j + 1 + z.1))
    refine le_trans (probMono (Q := fun y => (Event.path k y).site (j + 1 + z.1)
      = (Event.path k x).site (j + 1 + z.1))
      fun y hy => FrameOf.siteUnique (show (firstFrame k r j).atSite z.1 _ _ from hy) hx)
      (le_trans q ?_)
    rw [widthPow]
    have hcp := ceilingPower (n := 4 + k.val + (j + 1 + z.1)) (t := 11) lo (le_refl 11)
    rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div,
      le_div_iff₀ (by norm_num : (0 : ℚ) < 2048), one_mul]
    calc (ceiling (2 ^ (4 + k.val + (j + 1 + z.1))) : ℚ) * 2048
        = ((ceiling (2 ^ (4 + k.val + (j + 1 + z.1))) * 2 ^ 11 : ℕ) : ℚ) := by push_cast; norm_num
      _ ≤ ((2 ^ (4 + k.val + (j + 1 + z.1)) : ℕ) : ℚ) := by exact_mod_cast hcp
  · have e : ∀ x, ¬ Reentry.Uniform2754.HighSource.occupied k r j z x := not_exists.mp a
    simp [probability, Masks.ind, e, avgConst]

/-- On a `filtered` tile the width-aware exponent bound holds automatically:
`width·2^(j+1+z.1) ≥ 2048`.  (The floor conjunct `Return.floor k j ≤ z.1` in
`filtered` is exactly `11 ≤ 4+k+(j+1+z.1)`.) -/
theorem filteredWidth {m : Fin 9} (a : g ∈ filtered k n j m) (z : Tile) (hz : z ∈ g) :
    2048 ≤ Event.width k * 2 ^ (j + 1 + z.1) := by
  have hfloor := (mem_filter.mp a).2.2 z hz
  rw [widthPow]
  have hle : 11 ≤ 4 + k.val + (j + 1 + z.1) := by
    simp only [Return.floor] at hfloor; omega
  calc (2048 : ℕ) = 2 ^ 11 := by norm_num
    _ ≤ 2 ^ (4 + k.val + (j + 1 + z.1)) := Nat.pow_le_pow_right (by norm_num) hle

/-- Width-aware single-marker fee on a `filtered` tile: no date hypothesis needed, the
floor supplies the exponent bound and `inTime` the upper bound. -/
theorem occupiedFiltered {m : Fin 9} (a : g ∈ filtered k n j m) (r : Ticket)
    (z : Tile) (hz : z ∈ g) :
    probability (Reentry.Uniform2754.HighSource.occupied k r j z) ≤ 1 / 2048 := by
  have hfloor := (mem_filter.mp a).2.2 z hz
  have ht := inTime a z hz
  exact markerFeeWide k r z (by simp only [Return.floor] at hfloor; omega) (by omega)

/-- Width-aware marker mass: `markerMass` with the `32 ≤ j` hypothesis dropped.  The
`filtered` floor already forces each tile above the onset date, so every marker factor
is at most `1/2048` and the product is the existing `charge`. -/
theorem markerMassWide {m : Fin 9} (a : g ∈ filtered k n j m) (r : Ticket) :
    probability (markers k r j g) ≤ (1 / 2048 : ℚ) ^ g.length := by
  let P := fun i : Fin g.length => Reentry.Uniform2754.HighSource.occupied k r j (g.get i)
  change probability (Reentry.Uniform2754.HighSource.history P) ≤ _
  rw [historyProb]
  apply le_trans (b := ∏ _ : Fin g.length, (1 / 2048 : ℚ))
  · apply prod_le_prod (fun _ _ => probNN _)
    intro i _
    exact occupiedFiltered a r (g.get i) (List.get_mem g i)
  simp

#print axioms pointWide
#print axioms markerFeeWide
#print axioms markerMassWide
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
