import Uniform2752FinalPProductRankBridge7

/-!
Statement and proofs; built by the lead before landing.

Port of part 8 of carbon-a1 `Uniform2752FinalPProductRanksV2` (lines 4332-4940):
base-`2^224` unpacking, `pairPrefs`, `mergeMaxPref` (carbon §5a). Namespace `Uniform2754.ChainDetailed.Product.RankCert`, on the definitions of
`Uniform2752FinalPProductRankCertDefs`. Zero open inputs.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product.RankCert

open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open scoped Classical BigOperators

private local instance kindFiniteV2 : Fintype Reentry.Paired.ChainHistory.Kind :=
  ⟨{.center, .one, .two, .fresh, .older, .free}, fun c => by cases c <;> simp⟩

/-! ### Section 5: Base-`2^224` Unpacking, `pairPrefs`, `mergeMaxPref`, and `rankGroup_step_le` -/

def packBins : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => f 0 + uBaseNat * packBins n (fun i => f (i + 1))

theorem packBins_eq_sum :
    ∀ (n : ℕ) (f : ℕ → ℕ),
      packBins n f = ∑ i ∈ Finset.range n, f i * uBaseNat ^ i
  | 0, _ => by simp [packBins]
  | n + 1, f => by
      rw [packBins, packBins_eq_sum n (fun i => f (i + 1)),
        Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum]
      rw [Nat.add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring

theorem uBaseNat_eq : uBaseNat = 2 ^ 224 := by
  unfold uBaseNat
  rw [Nat.shiftLeft_eq, one_mul]

theorem uBaseNat_pos : 0 < uBaseNat := by
  rw [uBaseNat_eq]; positivity

theorem unpackBinsAux_packBins :
    ∀ (n : ℕ) (f : ℕ → ℕ) (acc : List ℕ),
      (∀ i < n, f i < uBaseNat) →
      unpackBinsAux n (packBins n f) acc = some (acc.reverse ++ (List.range n).map f)
  | 0, _, acc, _ => by simp [packBins, unpackBinsAux]
  | n + 1, f, acc, hf => by
      unfold packBins unpackBinsAux
      let rest := packBins n (fun i => f (i + 1))
      have hf0 : f 0 < uBaseNat := hf 0 (Nat.zero_lt_succ n)
      have hand : (f 0 + uBaseNat * rest) &&& uMaskNat = f 0 := by
        unfold uMaskNat
        have h1 : 1 <<< 224 = 2 ^ 224 := by rw [Nat.shiftLeft_eq, one_mul]
        rw [h1, Nat.and_two_pow_sub_one_eq_mod, ← uBaseNat_eq,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf0]
      have hshr : (f 0 + uBaseNat * rest) >>> 224 = rest := by
        rw [Nat.shiftRight_eq_div_pow, ← uBaseNat_eq, Nat.mul_comm uBaseNat rest,
          Nat.add_mul_div_right _ _ uBaseNat_pos, Nat.div_eq_of_lt hf0, Nat.zero_add]
      change unpackBinsAux n ((f 0 + uBaseNat * rest) >>> 224)
        (((f 0 + uBaseNat * rest) &&& uMaskNat) :: acc) = _
      rw [hand, hshr,
        unpackBinsAux_packBins n (fun i => f (i + 1)) (f 0 :: acc)
          (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi))]
      rw [List.reverse_cons, List.append_assoc, List.singleton_append,
        List.range_succ_eq_map, List.map_cons, List.map_map]
      try rfl

theorem scanPrefAux_spec :
    ∀ (xs : List ℕ) (cur : ℕ),
      (scanPrefAux cur xs).length = xs.length ∧
      (∀ idx < xs.length,
        (cur :: scanPrefAux cur xs).getD idx 0 ≤
          (cur :: scanPrefAux cur xs).getD (idx + 1) 0) ∧
      (∀ idx ≤ xs.length,
        (cur :: scanPrefAux cur xs).getD idx 0 = cur + (xs.take idx).sum)
  | [], cur => by
      refine ⟨rfl, fun _ h => (Nat.not_lt_zero _ h).elim, fun idx h => ?_⟩
      have h0 : idx = 0 := by simpa using h
      subst h0; simp [scanPrefAux]
  | x :: xs, cur => by
      obtain ⟨hlen, hmono, hget⟩ := scanPrefAux_spec xs (cur + x)
      refine ⟨by simp [scanPrefAux, hlen], fun idx hidx => ?_, fun idx hidx => ?_⟩
      · cases idx with
        | zero => simp [scanPrefAux]
        | succ idx =>
            have hlt : idx < xs.length := Nat.lt_of_succ_lt_succ hidx
            simpa only [scanPrefAux, List.getD_cons_succ] using hmono idx hlt
      · cases idx with
        | zero => simp [scanPrefAux]
        | succ idx =>
            have hle : idx ≤ xs.length := Nat.le_of_succ_le_succ hidx
            simp only [scanPrefAux, List.getD_cons_succ, hget idx hle,
              List.take_succ_cons, List.sum_cons]
            omega

/-- Invariant of a 17-entry weakly increasing prefix-sum vector. -/
def ValidPref (pref : List ℕ) : Prop :=
  pref.length = 17 ∧ ∀ idx < 16, pref.getD idx 0 ≤ pref.getD (idx + 1) 0

theorem unpackBinsAux_len :
    ∀ (n rem : ℕ) (acc bins : List ℕ),
      unpackBinsAux n rem acc = some bins → bins.length = acc.length + n
  | 0, rem, acc, bins, h => by
      unfold unpackBinsAux at h
      split_ifs at h with hr
      · injection h with h'; rw [← h', List.length_reverse, Nat.add_zero]
  | n + 1, rem, acc, bins, h => by
      unfold unpackBinsAux at h
      have ih := unpackBinsAux_len n (rem >>> 224) ((rem &&& uMaskNat) :: acc) bins h
      rw [List.length_cons] at ih
      omega

theorem decodeOneAB_valid {k targetM ab : ℕ} {allBins sVal : ℤ} {pref : List ℕ}
    (hdec : decodeOneAB k targetM ab allBins sVal = some pref) :
    ValidPref pref := by
  unfold decodeOneAB at hdec
  by_cases h1 : allBins ≤ 0
  · rw [if_pos h1] at hdec; cases hdec
  · rw [if_neg h1] at hdec
    by_cases h2 : (!(decide (allBins.toNat < uBaseNat))) = true
    · rw [if_pos h2] at hdec; cases hdec
    · rw [if_neg h2] at hdec
      let packed : ℤ := if 0 < k && (ab >>> 4) + (ab &&& 15) < k + targetM then sVal else 0
      change (if packed < 0 then none else _) = some pref at hdec
      by_cases h3 : packed < 0
      · rw [if_pos h3] at hdec; cases hdec
      · rw [if_neg h3] at hdec
        cases hunp : unpackBinsAux 16 packed.toNat [] with
        | none => rw [hunp] at hdec; cases hdec
        | some bins =>
            rw [hunp] at hdec
            try dsimp only at hdec
            by_cases h4 : allBins.toNat < bins.sum
            · rw [if_pos h4] at hdec; cases hdec
            · rw [if_neg h4] at hdec
              injection hdec with hpref
              subst hpref
              have hblen : bins.length = 16 := by
                have hl := unpackBinsAux_len 16 packed.toNat [] bins hunp
                simpa using hl
              obtain ⟨hslen, hsmono, _⟩ := scanPrefAux_spec bins (allBins.toNat - bins.sum)
              exact ⟨by simp [hslen, hblen], fun idx hidx => hsmono idx (hblen ▸ hidx)⟩

theorem decodeOneAB_exact_counts {k targetM ea eb : ℕ} (heb16 : eb < 16)
    (flat : ℕ) (fBin : ℕ → ℕ) {allBins sVal : ℤ} {pref : List ℕ}
    (hall : allBins = ((flat + ∑ β ∈ Finset.range 16, fBin β : ℕ) : ℤ))
    (hs : 0 < k → ea + eb < k + targetM →
      sVal = ((∑ β ∈ Finset.range 16, fBin β * uBaseNat ^ β : ℕ) : ℤ))
    (hzero : ¬ (0 < k ∧ ea + eb < k + targetM) → ∀ β < 16, fBin β = 0)
    (hdec : decodeOneAB k targetM (16 * ea + eb) allBins sVal = some pref) :
    ValidPref pref ∧
      ∀ idx ≤ 16, pref.getD idx 0 = flat + ∑ β ∈ Finset.range idx, fBin β := by
  have hvp := decodeOneAB_valid hdec
  refine ⟨hvp, ?_⟩
  unfold decodeOneAB at hdec
  by_cases h1 : allBins ≤ 0
  · rw [if_pos h1] at hdec; cases hdec
  · rw [if_neg h1] at hdec
    by_cases h2 : (!(decide (allBins.toNat < uBaseNat))) = true
    · rw [if_pos h2] at hdec; cases hdec
    · rw [if_neg h2] at hdec
      have hall_toNat : allBins.toNat = flat + ∑ β ∈ Finset.range 16, fBin β := by
        rw [hall]; rfl
      have hall_lt : flat + ∑ β ∈ Finset.range 16, fBin β < uBaseNat := by
        have hb_true : decide (allBins.toNat < uBaseNat) = true := by
          cases hd : decide (allBins.toNat < uBaseNat)
          · exfalso; exact h2 (by simp [hd])
          · rfl
        rw [← hall_toNat]
        exact of_decide_eq_true hb_true
      have hf_lt : ∀ β < 16, fBin β < uBaseNat := by
        intro β hβ
        have hle : fBin β ≤ ∑ β' ∈ Finset.range 16, fBin β' :=
          Finset.single_le_sum (f := fBin) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr hβ)
        omega
      obtain ⟨n1, n2⟩ := nibble_of_pair (a := ea) heb16
      let packed : ℤ :=
        if 0 < k && ((16 * ea + eb) >>> 4) + ((16 * ea + eb) &&& 15) < k + targetM
        then sVal else 0
      have hpacked_eq : packed = ((packBins 16 fBin : ℕ) : ℤ) := by
        dsimp only [packed]
        rw [n1, n2, packBins_eq_sum]
        by_cases hact : 0 < k ∧ ea + eb < k + targetM
        · have hactB : (decide (0 < k) && decide (ea + eb < k + targetM)) = true :=
            Bool.and_eq_true_iff.mpr ⟨decide_eq_true hact.1, decide_eq_true hact.2⟩
          change (if (decide (0 < k) && decide (ea + eb < k + targetM)) = true then sVal else 0) = _
          rw [if_pos hactB, hs hact.1 hact.2]
        · have hactB : ¬ ((decide (0 < k) && decide (ea + eb < k + targetM)) = true) := by
            intro hb
            obtain ⟨b1, b2⟩ := Bool.and_eq_true_iff.mp hb
            exact hact ⟨of_decide_eq_true b1, of_decide_eq_true b2⟩
          change (if (decide (0 < k) && decide (ea + eb < k + targetM)) = true then sVal else 0) = _
          rw [if_neg hactB]
          have hsum0 : ∑ β ∈ Finset.range 16, fBin β * uBaseNat ^ β = 0 :=
            Finset.sum_eq_zero fun β hβ => by
              rw [hzero hact β (Finset.mem_range.mp hβ), Nat.zero_mul]
          rw [hsum0]
          try rfl
      change (if packed < 0 then none else _) = some pref at hdec
      have hpacked_nn : ¬ (packed < 0) := by rw [hpacked_eq]; exact not_lt.mpr (Int.natCast_nonneg _)
      rw [if_neg hpacked_nn] at hdec
      have hpacked_nat : packed.toNat = packBins 16 fBin := by rw [hpacked_eq]; rfl
      rw [hpacked_nat, unpackBinsAux_packBins 16 fBin [] hf_lt, List.reverse_nil,
        List.nil_append] at hdec
      try dsimp only at hdec
      have hbins_sum : ((List.range 16).map fBin).sum = ∑ β ∈ Finset.range 16, fBin β := by
        rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
      rw [hall_toNat, hbins_sum] at hdec
      have hnlt_sb : ¬ (flat + ∑ β ∈ Finset.range 16, fBin β < ∑ β ∈ Finset.range 16, fBin β) :=
        by omega
      rw [if_neg hnlt_sb] at hdec
      injection hdec with hpref
      subst hpref
      have hsub_flat : (flat + ∑ β ∈ Finset.range 16, fBin β) - ∑ β ∈ Finset.range 16, fBin β = flat :=
        Nat.add_sub_cancel _ _
      rw [hsub_flat]
      obtain ⟨_, _, hget⟩ := scanPrefAux_spec ((List.range 16).map fBin) flat
      intro idx hidx
      have hlen16 : ((List.range 16).map fBin).length = 16 := by simp
      rw [hget idx (hlen16 ▸ hidx), ← List.map_take, List.take_range,
        Nat.min_eq_left hidx, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]

theorem evalPolyAB_sorted_cons {k₀ : ℕ} {v₀ : ℤ} {ps : PolyAB}
    (hp : ((k₀, v₀) :: ps).Pairwise (·.1 < ·.1)) (ab : ℕ) :
    (ab < k₀ → evalPolyAB ((k₀, v₀) :: ps) ab = 0) ∧
    (ab = k₀ → evalPolyAB ((k₀, v₀) :: ps) ab = v₀) ∧
    (k₀ < ab → evalPolyAB ((k₀, v₀) :: ps) ab = evalPolyAB ps ab) := by
  obtain ⟨hlt_all, _⟩ := List.pairwise_cons.mp hp
  have hzero_lt : ∀ (q : PolyAB), (∀ u ∈ q, ab < u.1) → evalPolyAB q ab = 0 := by
    intro q hq
    unfold evalPolyAB
    have hemp : q.filter (fun kv => kv.1 == ab) = [] := by
      rw [List.filter_eq_nil_iff]
      intro kv hkv heq
      have := hq kv hkv
      rw [beq_iff_eq.mp heq] at this
      omega
    rw [hemp]; rfl
  refine ⟨fun h => hzero_lt _ fun u hu => ?_, fun h => ?_, fun h => ?_⟩
  · rcases List.mem_cons.mp hu with rfl | hu'
    · exact h
    · exact lt_trans h (hlt_all u hu')
  · subst h
    rw [evalPolyAB_cons, if_pos rfl, hzero_lt ps (fun u hu => hlt_all u hu), add_zero]
  · rw [evalPolyAB_cons, if_neg (by omega), zero_add]

theorem pairPrefsFuel_spec :
    ∀ (fuel k targetM : ℕ) (tPoly sPoly : PolyAB) (rows : List (ℕ × List ℕ)),
      tPoly.length + sPoly.length ≤ fuel →
      tPoly.Pairwise (·.1 < ·.1) →
      sPoly.Pairwise (·.1 < ·.1) →
      pairPrefsFuel fuel k targetM tPoly sPoly = some rows →
      rows.Pairwise (·.1 < ·.1) ∧
        (∀ pr ∈ rows, (∃ u ∈ tPoly, u.1 = pr.1) ∧ ValidPref pr.2) ∧
        (∀ ab : ℕ, 0 < evalPolyAB tPoly ab →
          ∃ pref, (ab, pref) ∈ rows ∧
            decodeOneAB k targetM ab (evalPolyAB tPoly ab) (evalPolyAB sPoly ab) = some pref)
  | 0, _, _, [], [], rows, _, _, _, h => by
      unfold pairPrefsFuel at h
      injection h with hr; subst hr
      exact ⟨List.Pairwise.nil, fun _ hm => (List.not_mem_nil hm).elim,
        fun _ hpos => by simp [evalPolyAB_nil] at hpos⟩
  | 0, _, _, _ :: _, _, _, hlen, _, _, _ => by simp at hlen
  | 0, _, _, [], _ :: _, _, hlen, _, _, _ => by simp at hlen
  | _ + 1, _, _, [], [], rows, _, _, _, h => by
      unfold pairPrefsFuel at h
      injection h with hr; subst hr
      exact ⟨List.Pairwise.nil, fun _ hm => (List.not_mem_nil hm).elim,
        fun _ hpos => by simp [evalPolyAB_nil] at hpos⟩
  | fuel + 1, k, targetM, [], (kb, vb) :: qs, rows, hlen, ht, hs, h => by
      unfold pairPrefsFuel at h
      split_ifs at h with hbad
      obtain ⟨_, hqs_pw⟩ := List.pairwise_cons.mp hs
      obtain ⟨hpw_r, hmem_r, _⟩ := pairPrefsFuel_spec fuel k targetM [] qs rows
        (by simp only [List.length_nil, List.length_cons] at hlen ⊢; omega)
        ht hqs_pw h
      -- The third conjunct is vacuous (`evalPolyAB [] ab = 0`). Taking it from the recursive
      -- call, whose `sPoly` differs, made the kernel unfold `decodeOneAB` symbolically (1,420 s).
      exact ⟨hpw_r, hmem_r, fun ab hpos => by
        rw [evalPolyAB_nil] at hpos; exact absurd hpos (lt_irrefl 0)⟩
  | fuel + 1, k, targetM, (ka, va) :: ps, [], rows, hlen, ht, hs, h => by
      unfold pairPrefsFuel at h
      obtain ⟨hps_lt, hps_pw⟩ := List.pairwise_cons.mp ht
      have hfl : ps.length + ([] : PolyAB).length ≤ fuel := by
        simp only [List.length_cons, List.length_nil] at hlen ⊢; omega
      by_cases hva_neg : va < 0
      · rw [if_pos hva_neg] at h; cases h
      · rw [if_neg hva_neg] at h
        by_cases hva0 : (va == 0) = true
        · rw [if_pos hva0] at h
          obtain ⟨hpw_r, hmem_r, hpos_r⟩ := pairPrefsFuel_spec fuel k targetM ps [] rows hfl hps_pw hs h
          refine ⟨hpw_r, fun pr hpr =>
            ⟨let ⟨⟨u, hu, he⟩, _⟩ := hmem_r pr hpr; ⟨u, List.mem_cons_of_mem _ hu, he⟩,
             (hmem_r pr hpr).2⟩,
            fun ab hpos => ?_⟩
          obtain ⟨c1, c2, c3⟩ := evalPolyAB_sorted_cons ht ab
          by_cases hlt : ab < ka
          · rw [c1 hlt] at hpos; omega
          · by_cases heq : ab = ka
            · rw [c2 heq, beq_iff_eq.mp hva0] at hpos; omega
            · rw [c3 (by omega)] at hpos ⊢
              exact hpos_r ab hpos
        · rw [if_neg hva0] at h
          cases hd : decodeOneAB k targetM ka va 0 with
          | none => rw [hd] at h; cases h
          | some pref0 =>
              cases hr : pairPrefsFuel fuel k targetM ps [] with
              | none => rw [hd, hr] at h; cases h
              | some rest =>
                  rw [hd, hr] at h
                  injection h with hrows
                  subst hrows
                  obtain ⟨hpw_r, hmem_r, hpos_r⟩ :=
                    pairPrefsFuel_spec fuel k targetM ps [] rest hfl hps_pw hs hr
                  refine ⟨List.pairwise_cons.mpr ⟨fun pr hpr => ?_, hpw_r⟩,
                    fun pr hpr => ?_, fun ab hpos => ?_⟩
                  · obtain ⟨⟨u, hu, he⟩, _⟩ := hmem_r pr hpr
                    rw [← he]; exact hps_lt u hu
                  · rcases List.mem_cons.mp hpr with rfl | hpr'
                    · exact ⟨⟨(ka, va), List.mem_cons_self .., rfl⟩, decodeOneAB_valid hd⟩
                    · obtain ⟨⟨u, hu, he⟩, hvp⟩ := hmem_r pr hpr'
                      exact ⟨⟨u, List.mem_cons_of_mem _ hu, he⟩, hvp⟩
                  · obtain ⟨c1, c2, c3⟩ := evalPolyAB_sorted_cons ht ab
                    by_cases hlt : ab < ka
                    · rw [c1 hlt] at hpos; omega
                    · by_cases heq : ab = ka
                      · subst heq
                        rw [c2 rfl]
                        exact ⟨pref0, List.mem_cons_self .., hd⟩
                      · rw [c3 (by omega)] at hpos ⊢
                        obtain ⟨pf, hpf, hdec_pf⟩ := hpos_r ab hpos
                        exact ⟨pf, List.mem_cons_of_mem _ hpf, hdec_pf⟩
  | fuel + 1, k, targetM, (ka, va) :: ps, (kb, vb) :: qs, rows, hlen, ht, hs, h => by
      unfold pairPrefsFuel at h
      obtain ⟨hps_lt, hps_pw⟩ := List.pairwise_cons.mp ht
      obtain ⟨hqs_lt, hqs_pw⟩ := List.pairwise_cons.mp hs
      by_cases hba : kb < ka
      · rw [if_pos hba] at h
        split_ifs at h with hbad
        have hfl : ((ka, va) :: ps).length + qs.length ≤ fuel := by
          simp only [List.length_cons] at hlen ⊢; omega
        obtain ⟨hpw_r, hmem_r, hpos_r⟩ :=
          pairPrefsFuel_spec fuel k targetM ((ka, va) :: ps) qs rows hfl ht hqs_pw h
        refine ⟨hpw_r, hmem_r, fun ab hpos => ?_⟩
        obtain ⟨t1, _, _⟩ := evalPolyAB_sorted_cons ht ab
        have hka_le : ka ≤ ab := by
          by_contra hlt
          have := t1 (Nat.lt_of_not_le hlt)
          omega
        obtain ⟨_, _, s3⟩ := evalPolyAB_sorted_cons hs ab
        rw [s3 (lt_of_lt_of_le hba hka_le)]
        exact hpos_r ab hpos
      · rw [if_neg hba] at h
        by_cases hab_k : ka < kb
        · rw [if_pos hab_k] at h
          have hfl : ps.length + ((kb, vb) :: qs).length ≤ fuel := by
            simp only [List.length_cons] at hlen ⊢; omega
          by_cases hva_neg : va < 0
          · rw [if_pos hva_neg] at h; cases h
          · rw [if_neg hva_neg] at h
            by_cases hva0 : (va == 0) = true
            · rw [if_pos hva0] at h
              obtain ⟨hpw_r, hmem_r, hpos_r⟩ :=
                pairPrefsFuel_spec fuel k targetM ps ((kb, vb) :: qs) rows hfl hps_pw hs h
              refine ⟨hpw_r, fun pr hpr =>
                ⟨let ⟨⟨u, hu, he⟩, _⟩ := hmem_r pr hpr; ⟨u, List.mem_cons_of_mem _ hu, he⟩,
                 (hmem_r pr hpr).2⟩, fun ab hpos => ?_⟩
              obtain ⟨t1, t2, t3⟩ := evalPolyAB_sorted_cons ht ab
              by_cases hlt : ab < ka
              · rw [t1 hlt] at hpos; omega
              · by_cases heq : ab = ka
                · rw [t2 heq, beq_iff_eq.mp hva0] at hpos; omega
                · rw [t3 (by omega)] at hpos ⊢
                  exact hpos_r ab hpos
            · rw [if_neg hva0] at h
              cases hd : decodeOneAB k targetM ka va 0 with
              | none => rw [hd] at h; cases h
              | some pref0 =>
                  cases hr : pairPrefsFuel fuel k targetM ps ((kb, vb) :: qs) with
                  | none => rw [hd, hr] at h; cases h
                  | some rest =>
                      rw [hd, hr] at h
                      injection h with hrows
                      subst hrows
                      obtain ⟨hpw_r, hmem_r, hpos_r⟩ :=
                        pairPrefsFuel_spec fuel k targetM ps ((kb, vb) :: qs) rest hfl hps_pw hs hr
                      refine ⟨List.pairwise_cons.mpr ⟨fun pr hpr => ?_, hpw_r⟩,
                        fun pr hpr => ?_, fun ab hpos => ?_⟩
                      · obtain ⟨⟨u, hu, he⟩, _⟩ := hmem_r pr hpr
                        rw [← he]; exact hps_lt u hu
                      · rcases List.mem_cons.mp hpr with rfl | hpr'
                        · exact ⟨⟨(ka, va), List.mem_cons_self .., rfl⟩, decodeOneAB_valid hd⟩
                        · obtain ⟨⟨u, hu, he⟩, hvp⟩ := hmem_r pr hpr'
                          exact ⟨⟨u, List.mem_cons_of_mem _ hu, he⟩, hvp⟩
                      · obtain ⟨t1, t2, t3⟩ := evalPolyAB_sorted_cons ht ab
                        by_cases hlt : ab < ka
                        · rw [t1 hlt] at hpos; omega
                        · by_cases heq : ab = ka
                          · subst heq
                            obtain ⟨s1, _, _⟩ := evalPolyAB_sorted_cons hs ab
                            rw [t2 rfl, s1 hab_k]
                            exact ⟨pref0, List.mem_cons_self .., hd⟩
                          · rw [t3 (by omega)] at hpos ⊢
                            obtain ⟨pf, hpf, hdec_pf⟩ := hpos_r ab hpos
                            exact ⟨pf, List.mem_cons_of_mem _ hpf, hdec_pf⟩
        · rw [if_neg hab_k] at h
          have hkeq : ka = kb := by omega
          subst hkeq
          have hfl : ps.length + qs.length ≤ fuel := by
            simp only [List.length_cons] at hlen; omega
          by_cases hva_neg : va < 0
          · rw [if_pos hva_neg] at h; cases h
          · rw [if_neg hva_neg] at h
            by_cases hva0 : (va == 0) = true
            · rw [if_pos hva0] at h
              split_ifs at h with hbad
              obtain ⟨hpw_r, hmem_r, hpos_r⟩ :=
                pairPrefsFuel_spec fuel k targetM ps qs rows hfl hps_pw hqs_pw h
              refine ⟨hpw_r, fun pr hpr =>
                ⟨let ⟨⟨u, hu, he⟩, _⟩ := hmem_r pr hpr; ⟨u, List.mem_cons_of_mem _ hu, he⟩,
                 (hmem_r pr hpr).2⟩, fun ab hpos => ?_⟩
              obtain ⟨t1, t2, t3⟩ := evalPolyAB_sorted_cons ht ab
              obtain ⟨_, _, s3⟩ := evalPolyAB_sorted_cons hs ab
              by_cases hlt : ab < ka
              · rw [t1 hlt] at hpos; omega
              · by_cases heq : ab = ka
                · rw [t2 heq, beq_iff_eq.mp hva0] at hpos; omega
                · rw [t3 (by omega)] at hpos
                  try rw [t3 (by omega)]
                  try rw [s3 (by omega)]
                  exact hpos_r ab hpos
            · rw [if_neg hva0] at h
              cases hd : decodeOneAB k targetM ka va vb with
              | none => rw [hd] at h; cases h
              | some pref0 =>
                  cases hr : pairPrefsFuel fuel k targetM ps qs with
                  | none => rw [hd, hr] at h; cases h
                  | some rest =>
                      rw [hd, hr] at h
                      injection h with hrows
                      subst hrows
                      obtain ⟨hpw_r, hmem_r, hpos_r⟩ :=
                        pairPrefsFuel_spec fuel k targetM ps qs rest hfl hps_pw hqs_pw hr
                      refine ⟨List.pairwise_cons.mpr ⟨fun pr hpr => ?_, hpw_r⟩,
                        fun pr hpr => ?_, fun ab hpos => ?_⟩
                      · obtain ⟨⟨u, hu, he⟩, _⟩ := hmem_r pr hpr
                        rw [← he]; exact hps_lt u hu
                      · rcases List.mem_cons.mp hpr with rfl | hpr'
                        · exact ⟨⟨(ka, va), List.mem_cons_self .., rfl⟩, decodeOneAB_valid hd⟩
                        · obtain ⟨⟨u, hu, he⟩, hvp⟩ := hmem_r pr hpr'
                          exact ⟨⟨u, List.mem_cons_of_mem _ hu, he⟩, hvp⟩
                      · obtain ⟨t1, t2, t3⟩ := evalPolyAB_sorted_cons ht ab
                        obtain ⟨_, s2, s3⟩ := evalPolyAB_sorted_cons hs ab
                        by_cases hlt : ab < ka
                        · rw [t1 hlt] at hpos; omega
                        · by_cases heq : ab = ka
                          · subst heq
                            rw [t2 rfl, s2 rfl]
                            exact ⟨pref0, List.mem_cons_self .., hd⟩
                          · rw [t3 (by omega)] at hpos
                            try rw [t3 (by omega)]
                            try rw [s3 (by omega)]
                            obtain ⟨pf, hpf, hdec_pf⟩ := hpos_r ab hpos
                            exact ⟨pf, List.mem_cons_of_mem _ hpf, hdec_pf⟩

theorem zipWith_max_getD :
    ∀ (va vb : List ℕ) (idx : ℕ),
      va.length = vb.length → idx < va.length →
      (List.zipWith max va vb).getD idx 0 = max (va.getD idx 0) (vb.getD idx 0)
  | [], _, idx, _, h => (Nat.not_lt_zero _ h).elim
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | a :: as, b :: bs, 0, _, _ => rfl
  | a :: as, b :: bs, idx + 1, hlen, hlt =>
      zipWith_max_getD as bs idx (Nat.succ.inj hlen) (Nat.lt_of_succ_lt_succ hlt)

theorem validPref_zipWith_max {va vb : List ℕ}
    (ha : ValidPref va) (hb : ValidPref vb) :
    ValidPref (List.zipWith max va vb) ∧
      (∀ idx ≤ 16, va.getD idx 0 ≤ (List.zipWith max va vb).getD idx 0) ∧
      (∀ idx ≤ 16, vb.getD idx 0 ≤ (List.zipWith max va vb).getD idx 0) := by
  have hlen_eq : va.length = vb.length := ha.1.trans hb.1.symm
  have hzlen : (List.zipWith max va vb).length = 17 := by
    rw [List.length_zipWith, ha.1, hb.1]; rfl
  refine ⟨⟨hzlen, fun idx hidx => ?_⟩, fun idx hidx => ?_, fun idx hidx => ?_⟩
  · rw [zipWith_max_getD va vb idx hlen_eq (by rw [ha.1]; omega),
      zipWith_max_getD va vb (idx + 1) hlen_eq (by rw [ha.1]; omega)]
    exact max_le_max (ha.2 idx hidx) (hb.2 idx hidx)
  · rw [zipWith_max_getD va vb idx hlen_eq (by rw [ha.1]; omega)]
    exact le_max_left _ _
  · rw [zipWith_max_getD va vb idx hlen_eq (by rw [ha.1]; omega)]
    exact le_max_right _ _

theorem mergeMaxPrefFuel_spec :
    ∀ (fuel : ℕ) (p q : List (ℕ × List ℕ)),
      p.length + q.length ≤ fuel →
      p.Pairwise (·.1 < ·.1) → q.Pairwise (·.1 < ·.1) →
      (∀ pr ∈ p, ValidPref pr.2) → (∀ pr ∈ q, ValidPref pr.2) →
      let out := mergeMaxPrefFuel fuel p q
      out.Pairwise (·.1 < ·.1) ∧
        (∀ pr ∈ out, ((∃ u ∈ p, u.1 = pr.1) ∨ (∃ v ∈ q, v.1 = pr.1)) ∧ ValidPref pr.2) ∧
        (∀ ab pref, (ab, pref) ∈ p →
          ∃ pref', (ab, pref') ∈ out ∧ ∀ idx ≤ 16, pref.getD idx 0 ≤ pref'.getD idx 0) ∧
        (∀ ab pref, (ab, pref) ∈ q →
          ∃ pref', (ab, pref') ∈ out ∧ ∀ idx ≤ 16, pref.getD idx 0 ≤ pref'.getD idx 0)
  | fu, [], q, _, _, hq_pw, _, hq_vp =>
      ⟨by cases fu <;> simpa [mergeMaxPrefFuel] using hq_pw,
       fun pr hpr =>
        have hq_mem : pr ∈ q := by cases fu <;> simpa [mergeMaxPrefFuel] using hpr
        ⟨Or.inr ⟨pr, hq_mem, rfl⟩, hq_vp pr hq_mem⟩,
       fun _ _ h => (List.not_mem_nil h).elim,
       fun ab pref h => ⟨pref, by cases fu <;> simpa [mergeMaxPrefFuel] using h,
         fun _ _ => le_rfl⟩⟩
  | fu, (ka, va) :: ps, [], _, hp_pw, _, hp_vp, _ =>
      ⟨by cases fu <;> simpa [mergeMaxPrefFuel] using hp_pw,
       fun pr hpr =>
        have hp_mem : pr ∈ (ka, va) :: ps := by cases fu <;> simpa [mergeMaxPrefFuel] using hpr
        ⟨Or.inl ⟨pr, hp_mem, rfl⟩, hp_vp pr hp_mem⟩,
       fun ab pref h => ⟨pref, by cases fu <;> simpa [mergeMaxPrefFuel] using h,
         fun _ _ => le_rfl⟩,
       fun _ _ h => (List.not_mem_nil h).elim⟩
  | 0, _ :: _, _ :: _, hlen, _, _, _, _ => by simp at hlen
  | fuel + 1, (ka, va) :: ps, (kb, vb) :: qs, hlen, hp_pw, hq_pw, hp_vp, hq_vp => by
      obtain ⟨hps_lt, hps_pw⟩ := List.pairwise_cons.mp hp_pw
      obtain ⟨hqs_lt, hqs_pw⟩ := List.pairwise_cons.mp hq_pw
      unfold mergeMaxPrefFuel
      by_cases h1 : ka < kb
      · rw [if_pos h1]
        have hfl : ps.length + ((kb, vb) :: qs).length ≤ fuel := by
          simp only [List.length_cons] at hlen ⊢; omega
        obtain ⟨hpw_r, hmem_r, hdom_p, hdom_q⟩ := mergeMaxPrefFuel_spec fuel ps ((kb, vb) :: qs)
          hfl hps_pw hq_pw (fun pr h => hp_vp pr (List.mem_cons_of_mem _ h)) hq_vp
        refine ⟨List.pairwise_cons.mpr ⟨fun pr hpr => ?_, hpw_r⟩, fun pr hpr => ?_,
          fun ab pref h => ?_, fun ab pref h => ?_⟩
        · rcases (hmem_r pr hpr).1 with ⟨u, hu, he⟩ | ⟨v, hv, he⟩
          · rw [← he]; exact hps_lt u hu
          · rw [← he]
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact h1
            · exact lt_trans h1 (hqs_lt v hv')
        · rcases List.mem_cons.mp hpr with rfl | hpr'
          · exact ⟨Or.inl ⟨(ka, va), List.mem_cons_self .., rfl⟩,
              hp_vp (ka, va) (List.mem_cons_self ..)⟩
          · obtain ⟨hor, hvp⟩ := hmem_r pr hpr'
            refine ⟨?_, hvp⟩
            rcases hor with ⟨u, hu, he⟩ | hv
            · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, he⟩
            · exact Or.inr hv
        · rcases List.mem_cons.mp h with heq | h'
          · injection heq with e1 e2; subst e1 e2
            exact ⟨_, List.mem_cons_self .., fun _ _ => le_rfl⟩
          · obtain ⟨pf', hpf', hle⟩ := hdom_p ab pref h'
            exact ⟨pf', List.mem_cons_of_mem _ hpf', hle⟩
        · obtain ⟨pf', hpf', hle⟩ := hdom_q ab pref h
          exact ⟨pf', List.mem_cons_of_mem _ hpf', hle⟩
      · rw [if_neg h1]
        by_cases h2 : kb < ka
        · rw [if_pos h2]
          have hfl : ((ka, va) :: ps).length + qs.length ≤ fuel := by
            simp only [List.length_cons] at hlen ⊢; omega
          obtain ⟨hpw_r, hmem_r, hdom_p, hdom_q⟩ := mergeMaxPrefFuel_spec fuel ((ka, va) :: ps) qs
            hfl hp_pw hqs_pw hp_vp (fun pr h => hq_vp pr (List.mem_cons_of_mem _ h))
          refine ⟨List.pairwise_cons.mpr ⟨fun pr hpr => ?_, hpw_r⟩, fun pr hpr => ?_,
            fun ab pref h => ?_, fun ab pref h => ?_⟩
          · rcases (hmem_r pr hpr).1 with ⟨u, hu, he⟩ | ⟨v, hv, he⟩
            · rw [← he]
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact h2
              · exact lt_trans h2 (hps_lt u hu')
            · rw [← he]; exact hqs_lt v hv
          · rcases List.mem_cons.mp hpr with rfl | hpr'
            · exact ⟨Or.inr ⟨(kb, vb), List.mem_cons_self .., rfl⟩,
                hq_vp (kb, vb) (List.mem_cons_self ..)⟩
            · obtain ⟨hor, hvp⟩ := hmem_r pr hpr'
              refine ⟨?_, hvp⟩
              rcases hor with hu | ⟨v, hv, he⟩
              · exact Or.inl hu
              · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩
          · obtain ⟨pf', hpf', hle⟩ := hdom_p ab pref h
            exact ⟨pf', List.mem_cons_of_mem _ hpf', hle⟩
          · rcases List.mem_cons.mp h with heq | h'
            · injection heq with e1 e2; subst e1 e2
              exact ⟨_, List.mem_cons_self .., fun _ _ => le_rfl⟩
            · obtain ⟨pf', hpf', hle⟩ := hdom_q ab pref h'
              exact ⟨pf', List.mem_cons_of_mem _ hpf', hle⟩
        · rw [if_neg h2]
          have hkeq : ka = kb := by omega
          subst hkeq
          have hfl : ps.length + qs.length ≤ fuel := by
            simp only [List.length_cons] at hlen; omega
          obtain ⟨hpw_r, hmem_r, hdom_p, hdom_q⟩ := mergeMaxPrefFuel_spec fuel ps qs
            hfl hps_pw hqs_pw
            (fun pr h => hp_vp pr (List.mem_cons_of_mem _ h))
            (fun pr h => hq_vp pr (List.mem_cons_of_mem _ h))
          obtain ⟨hvp_z, hle_a, hle_b⟩ := validPref_zipWith_max
            (hp_vp (ka, va) (List.mem_cons_self ..))
            (hq_vp (ka, vb) (List.mem_cons_self ..))
          refine ⟨List.pairwise_cons.mpr ⟨fun pr hpr => ?_, hpw_r⟩, fun pr hpr => ?_,
            fun ab pref h => ?_, fun ab pref h => ?_⟩
          · rcases (hmem_r pr hpr).1 with ⟨u, hu, he⟩ | ⟨v, hv, he⟩
            · rw [← he]; exact hps_lt u hu
            · rw [← he]; exact hqs_lt v hv
          · rcases List.mem_cons.mp hpr with rfl | hpr'
            · exact ⟨Or.inl ⟨(ka, va), List.mem_cons_self .., rfl⟩, hvp_z⟩
            · obtain ⟨hor, hvp⟩ := hmem_r pr hpr'
              refine ⟨?_, hvp⟩
              rcases hor with ⟨u, hu, he⟩ | ⟨v, hv, he⟩
              · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, he⟩
              · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩
          · rcases List.mem_cons.mp h with heq | h'
            · injection heq with e1 e2; subst e1 e2
              exact ⟨List.zipWith max pref vb, List.mem_cons_self .., hle_a⟩
            · obtain ⟨pf', hpf', hle⟩ := hdom_p ab pref h'
              exact ⟨pf', List.mem_cons_of_mem _ hpf', hle⟩
          · rcases List.mem_cons.mp h with heq | h'
            · injection heq with e1 e2; subst e1 e2
              exact ⟨List.zipWith max va pref, List.mem_cons_self .., hle_b⟩
            · obtain ⟨pf', hpf', hle⟩ := hdom_q ab pref h'
              exact ⟨pf', List.mem_cons_of_mem _ hpf', hle⟩

theorem mergeMaxPref_spec {p q : List (ℕ × List ℕ)}
    (hp_pw : p.Pairwise (·.1 < ·.1)) (hq_pw : q.Pairwise (·.1 < ·.1))
    (hp_vp : ∀ pr ∈ p, ValidPref pr.2) (hq_vp : ∀ pr ∈ q, ValidPref pr.2) :
    let out := mergeMaxPref p q
    out.Pairwise (·.1 < ·.1) ∧
      (∀ pr ∈ out, ValidPref pr.2) ∧
      (∀ ab pref, (ab, pref) ∈ p →
        ∃ pref', (ab, pref') ∈ out ∧ ∀ idx ≤ 16, pref.getD idx 0 ≤ pref'.getD idx 0) ∧
      (∀ ab pref, (ab, pref) ∈ q →
        ∃ pref', (ab, pref') ∈ out ∧ ∀ idx ≤ 16, pref.getD idx 0 ≤ pref'.getD idx 0) := by
  intro out
  obtain ⟨h1, h2, h3, h4⟩ := mergeMaxPrefFuel_spec (p.length + q.length) p q
    le_rfl hp_pw hq_pw hp_vp hq_vp
  exact ⟨h1, fun pr hpr => (h2 pr hpr).2, h3, h4⟩

end Uniform2754.ChainDetailed.Product.RankCert
