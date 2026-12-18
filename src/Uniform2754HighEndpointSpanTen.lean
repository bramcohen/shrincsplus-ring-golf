import Uniform2754HighEndpointMomentRow
/-!
The coarse cells at date 35 (span `min 11 (45-35) = 10`, classes 0..3, sizes 3..6) priced by the
review's projected formula (danieljperry-c1, D1 endpoints).

No return machinery is needed here: at sizes below 11 the review's c = 1, 2 coefficients are 0,
and the c = 0 coefficient equals the span-10 template count, `shapeCount 10 m = coeff 0 m` for
m = 3..6 (1, 3, 8, 27, 84 at m = 2..6, checked by `decide`).  The existing `mixture` /
`projection` bound charges size `m` at degree `m` (no trim below size 12), with `Q` the population
mass times `sizeFactor m = 1`, so the cell price is the review's c = 0 term exactly.

`spanTenCell`: `MassBound` + `RowFits` at a date-35 cell give the cell's `ProjectedSound`
inequality; `projectedSound_of_rows'` extends `projectedSound_of_rows` to every date `j ≤ 35`
(at `j = 35`, `Cell` already forces class ≤ 3).

No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
namespace Forest.Physical
namespace Link

open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.OrbitBill
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000

theorem shapeTen {m : ℕ} (lo : 3 ≤ m) (hi : m ≤ 6) : shapeCount 10 m = genC 0 m := by
  rw [show genC 0 m = _root_.Uniform2754.EndCovers.coeff 0 m from
    _root_.Uniform2754.EndCoverWired.genCount_eq_coeff 0 m]
  interval_cases m <;> decide +kernel

theorem sizesTen {n : ℕ} (cl : Fin 9) (hcl : cl.val ≤ 3) {m : ℕ} (hm : m ∈ sizes n 10 cl) :
    m = cl.val + 3 ∧ m ≤ n := by
  unfold sizes at hm
  obtain ⟨h1, h2, h3⟩ := mem_filter.mp hm
  have r := mem_Icc.mp h1
  have := congrArg Fin.val h2
  simp [classOf] at this
  unfold degree trim at h3
  simp at h3
  omega

variable {k : Fin 3} {n j : ℕ} {I : Type}

/-- Size `m ≤ 6` at span 10: the review's c = 0 term. -/
theorem payTen (last : j + 10 ≤ 46) (x : Ticket) (s : Finset I) (v : I → Population k n j x)
    (cover : ∀ b, LateCount.Full.prior k j x b → ∃ a ∈ s, history (v a).H b)
    (m : ℕ) (lo : 3 ≤ m) (hi : m ≤ 6) :
    probability (bySize k x j 10 m (LateCount.Full.prior (n:=n) k j x)) ≤
      (genC 0 m : ℚ) * ∑ a ∈ s, (v a).mass m := by
  have sf : sizeFactor m = 1 := by unfold sizeFactor; rw [if_neg (by omega)]
  have dg : degree 10 m = m := by unfold degree trim; simp
  have base := _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.mixture
    (A := fun x => LateCount.Full.prior (n:=n) k j x) s x m (by norm_num : 10 ≤ 11)
    (fun a => probability (history (v a).H) * sizeFactor m)
    (fun a => (v a).unit) (fun a => history (v a).H)
    (fun a _ => mul_nonneg (probNN _) (by rw [sf]; norm_num)) (fun a _ => (v a).rateNN) cover
    (by
      intro a _ b xs hb e len
      have sub : ∀ y ∈ _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.retain 10 m xs, y ∈ xs := by
        unfold _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.retain trim
        simp
      have := (v a).upper (by norm_num) last hb e _ sub
      rwa [len] at this)
  rw [dg] at base
  refine base.trans ?_
  have card : ((templates 10 m).card : ℚ) ≤ genC 0 m := by
    rw [← shapeTen lo hi]
    exact Nat.cast_le.mpr (shapeBound 10 m (by norm_num) (by norm_num) (by omega))
  have nn : 0 ≤ ∑ a ∈ s, probability (history (v a).H) * sizeFactor m *
      orderedCost univ (v a).unit m := by
    apply sum_nonneg; intro a _
    rw [sf, mul_one]
    unfold orderedCost subsetCost
    exact mul_nonneg (probNN _) (mul_nonneg (by positivity)
      (sum_nonneg (fun _ _ => prod_nonneg (fun u _ => (v a).rateNN u))))
  refine (mul_le_mul_of_nonneg_right card nn).trans (le_of_eq ?_)
  congr 1
  apply sum_congr rfl; intro a _
  unfold Population.mass
  rw [sf, mul_one]

/-- **A date-35 cell**, class `cl ≤ 3`, from the moment row. -/
theorem spanTenCell (k : Fin 3) (e : ℕ) (cl : Fin 9) (hcl : cl.val ≤ 3)
    (Mt : ℕ → ℚ) (T : ℚ) (Mr : ℕ → ℚ)
    (mass : MassBound k (e+1) 35 Mt) (fits : RowFits k e 35 Mt T Mr) :
    cellWeight k e 35 * physCost k (e+1) 35 cl ≤ reviewProjected T Mr (e+1) 35 (cl.val + 3) := by
  obtain ⟨I, s, v, cover, upper⟩ := mass
  have nnM : ∀ d ≤ e+1, 0 ≤ Mt d := fun d hd => (fits d hd).1
  -- the cell price, through afterLeaf
  have occ : physCost k (e+1) 35 cl ≤
      Load.unitCap k * (avg (fun x => ∑ m ∈ sizes (e+1) 10 cl,
        (genC 0 m : ℚ) * ∑ a ∈ s x, (v x a).mass m) * leafFactor (e+1) 36) := by
    show occurrenceCost (completeClass 35 10 (by norm_num) cl) k (e+1) ≤ _
    exact afterLeaf (by norm_num) _ cl LateCount.Full.observed (fun _ _ q => q.1.1.2) _
      (fun x m hm => by
        have t := sizesTen cl hcl hm
        exact payTen (by norm_num) x (s x) (v x) (cover x) m (by omega) (by omega))
  have hupper : ∀ d ≤ e+1, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).mass d) ≤ Mt d :=
    upper
  set L : ℚ := (2 * ((e+1 : ℕ) : ℚ)) / 2 ^ min 11 (45 - 35)
  have hL : leafFactor (e+1) 36 ≤ L := by unfold leafFactor; exact min_le_right _ _
  have Lnn : 0 ≤ L := by positivity
  have fNN : ∀ c kk, kk ≤ e+1 → 0 ≤ (genC c kk : ℚ) * Mt kk * L * markD c kk / 1024^c :=
    fun c kk hk => div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (nnM kk hk)) Lnn) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) _)
  -- A: the moment row
  have A : Load.unitCap k * (avg (fun x => ∑ m ∈ sizes (e+1) 10 cl,
        (genC 0 m : ℚ) * ∑ a ∈ s x, (v x a).mass m) * leafFactor (e+1) 36) ≤
      (∑ m ∈ sizes (e+1) 10 cl, (genC 0 m : ℚ) * Mt m) * leafFactor (e+1) 36 := by
    rw [← mul_assoc, meanSum, mul_sum]
    apply mul_le_mul_of_nonneg_right _ (by unfold leafFactor; positivity)
    apply sum_le_sum; intro m hm
    rw [avgTimes, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hupper m (sizesTen cl hcl hm).2) (Nat.cast_nonneg _)
  -- B: the leaf factor and markDouble = 1
  have B : (∑ m ∈ sizes (e+1) 10 cl, (genC 0 m : ℚ) * Mt m) * leafFactor (e+1) 36 ≤
      ∑ m ∈ sizes (e+1) 10 cl, (genC 0 m : ℚ) * Mt m * L * markD 0 m / 1024^0 := by
    have S : 0 ≤ ∑ m ∈ sizes (e+1) 10 cl, (genC 0 m : ℚ) * Mt m :=
      sum_nonneg (fun m hm => mul_nonneg (Nat.cast_nonneg _) (nnM m (sizesTen cl hcl hm).2))
    refine (mul_le_mul_of_nonneg_left hL S).trans (le_of_eq ?_)
    rw [sum_mul]
    apply sum_congr rfl; intro m hm
    have t := sizesTen cl hcl hm
    have md : (markD 0 m : ℚ) = 1 := by
      unfold markD _root_.Uniform2754.EndMarker.markDouble
      rw [if_neg (by omega)]; norm_num
    rw [md, pow_zero, div_one, mul_one]
  -- C: into the c = 0 row of the review
  have C : ∑ m ∈ sizes (e+1) 10 cl, (genC 0 m : ℚ) * Mt m * L * markD 0 m / 1024^0 ≤
      ∑ kk ∈ range (e+1+1), (if min 11 (0 + kk) = cl.val + 3 then
        (genC 0 kk : ℚ) * Mt kk * L * markD 0 kk / 1024^0 else 0) := by
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hm
      have t := sizesTen cl hcl hm
      simp only [mem_filter, mem_range]
      omega
    · intro kk hk _
      exact fNN 0 kk (by simp only [mem_filter, mem_range] at hk; omega)
  -- D: the c = 0 row is one of three nonnegative rows
  have D : ∑ kk ∈ range (e+1+1), (if min 11 (0 + kk) = cl.val + 3 then
        (genC 0 kk : ℚ) * Mt kk * L * markD 0 kk / 1024^0 else 0) ≤
      reviewProjected 1 Mt (e+1) 35 (cl.val + 3) := by
    unfold reviewProjected
    rw [one_mul]
    refine le_of_eq_of_le ?_ (single_le_sum (f := fun c => ∑ kk ∈ range (e+1+1),
      if min 11 (c + kk) = cl.val + 3 then
        (genC c kk : ℚ) * Mt kk * L * markD c kk / 1024^c else 0) ?_ (mem_range.mpr (show 0 < 3 by norm_num)))
    · rfl
    · intro c _
      apply sum_nonneg; intro kk hk
      split_ifs
      · exact fNN c kk (by simp at hk; omega)
      · exact le_rfl
  have whole := occ.trans (A.trans (B.trans (C.trans D)))
  exact (mul_le_mul_of_nonneg_left whole (cellWeight_nonneg k e 35)).trans
    (reviewScale _ T Mt Mr _ (fun d hd => (fits d hd).2))

/-- **ProjectedSound from the rows**, every date `j ≤ 35`. -/
theorem projectedSound_of_rows' (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop)
    (T : Fin 3 → ℕ → ℕ → ℚ) (M : Fin 3 → ℕ → ℕ → ℕ → ℚ) (Mt : Fin 3 → ℕ → ℕ → ℕ → ℚ)
    (range : ∀ k e j (m : Fin 9), Cell k e j m → proj k (e+1) j m → e + 1 ≤ 77)
    (mass : ∀ k e j (m : Fin 9), Cell k e j m → proj k (e+1) j m → MassBound k (e+1) j (Mt k (e+1) j))
    (fits : ∀ k e j (m : Fin 9), Cell k e j m → proj k (e+1) j m →
      RowFits k e j (Mt k (e+1) j) (T k (e+1) j) (M k (e+1) j)) :
    ProjectedSound proj T M := by
  intro k e j m hc hp
  have hj : j < 36 := by unfold Cell at hc; omega
  by_cases h35 : j = 35
  · subst h35
    have hm : m.val ≤ 3 := by unfold Cell at hc; omega
    exact spanTenCell k e m hm _ _ _ (mass k e 35 m hc hp) (fits k e 35 m hc hp)
  · exact cellSound k e j m (range k e j m hc hp) (by omega) _ _ _ (mass k e j m hc hp)
      (fits k e j m hc hp)

#print axioms shapeTen
#print axioms sizesTen
#print axioms payTen
#print axioms spanTenCell
#print axioms projectedSound_of_rows'

end
end Link
end Forest.Physical
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
