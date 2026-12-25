import Uniform2752CapsHT0
import Uniform2752CapsHT1
import Uniform2752CapsHT2
import Uniform2752Search
import Mathlib.Tactic.FinCases

/-! Match-count shortages for the three lower trees. A site uses fresh
uniform residues at addresses chosen by the preceding draws. Different
sites need not have independent shortage events. -/

namespace Uniform2752.JoinTails
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Num.Cap2752
open Uniform2752.CountScreen
open Uniform2753.CountScreen (missFraction)
open Uniform2753.CountScreen.Rates
open Finset

/-- Width at the root and at each of the next eight depths. Each
certificate's child width is the next certificate's target. -/
def widths (i : Fin 3) : Vector ℕ 9 :=
  match i.val with
  | 0 => #v[898520, 10611, 2430, 1214, 448, 293, 129, 74, 64]
  | 1 => #v[1090041, 9270, 2283, 1185, 627, 344, 140, 81, 69]
  | _ => #v[1328199, 10988, 2482, 1237, 458, 293, 135, 105, 64]

def moduli (i : Fin 3) : Vector ℕ 8 :=
  match i.val with
  | 0 => #v[124, 512, 512, 128, 128, 32, 16, 16]
  | 1 => #v[78, 512, 512, 256, 131, 32, 17, 16]
  | _ => #v[90, 512, 512, 128, 120, 32, 32, 8]

def exponent (i : Fin 3) : ℕ :=
  match i.val with
  | 0 => 41
  | 1 => 46
  | _ => 52

theorem root_offers (i : Fin 3) : (widths i).get 0 = (data (i.val + 1)).offers := by
  fin_cases i <;> rfl

theorem pair_bound (i : Fin 3) (d : Fin 8) :
    pT (Fin ((moduli i).get d)) ((widths i).get d.succ) ((widths i).get d.succ)
      ((widths i).get d.castSucc) ≤ 1023 / 2 ^ (exponent i + 10) := by
  fin_cases i <;> fin_cases d
  · exact pairHT0_0
  · exact pairHT0_1
  · exact pairHT0_2
  · exact pairHT0_3
  · exact pairHT0_4
  · exact pairHT0_5
  · exact pairHT0_6
  · exact pairHT0_7
  · exact pairHT1_0
  · exact pairHT1_1
  · exact pairHT1_2
  · exact pairHT1_3
  · exact pairHT1_4
  · exact pairHT1_5
  · exact pairHT1_6
  · exact pairHT1_7
  · exact pairHT2_0
  · exact pairHT2_1
  · exact pairHT2_2
  · exact pairHT2_3
  · exact pairHT2_4
  · exact pairHT2_5
  · exact pairHT2_6
  · exact pairHT2_7

/-- A binary tree may omit some positions, e.g. along a short branch. -/
abbrev Site := Σ d : Fin 8, Fin (2 ^ d.val)

theorem site_count : Fintype.card Site = 255 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  decide

/-- After independent padding, a uniform sample splits into a prefix and
fresh residues. The prefix may include both child tapes. The padding
avoids a divisibility condition on the size of the original sample space. -/
structure Draw (i : Fin 3) (d : Fin 8) (Ω : Type) where
  Prefix : Type
  prefixFinite : Fintype Prefix
  prefixNonempty : Nonempty Prefix
  addresses : ℕ
  Pad : Type
  finite : Fintype Pad
  inhabited : Nonempty Pad
  split : Ω × Pad ≃ Prefix × (Fin addresses → Fin ((moduli i).get d))
  left : Prefix → Finset (Fin addresses)
  right : Prefix → Finset (Fin addresses)

variable {i : Fin 3} {d : Fin 8} {Ω : Type} [Fintype Ω]

/-- Only a shortage with adequate disjoint child inputs is charged here. -/
def Draw.test (x : Draw i d Ω) (ω : Ω × x.Pad) : Prop :=
  let p := (x.split ω).1
  let n := (widths i).get d.succ
  (Disjoint (x.left p) (x.right p) ∧ n ≤ #(x.left p) ∧ n ≤ #(x.right p)) ∧
    cntS id (x.left p) (x.right p) (x.split ω).2 < (widths i).get d.castSucc

/-- A shortage on the original space must persist for every padding value. -/
def Draw.short (x : Draw i d Ω) (ω : Ω) : Prop :=
  ∀ z, x.test (ω, z)

private theorem modulus_pos : ∀ i : Fin 3, ∀ d : Fin 8, 0 < (moduli i).get d := by decide

theorem Draw.short_le (x : Draw i d Ω) :
    pr x.short ≤ 1023 / 2 ^ (exponent i + 10) := by
  have : Nonempty (Fin ((moduli i).get d)) := ⟨⟨0, modulus_pos i d⟩⟩
  let _ := x.prefixFinite
  have := x.prefixNonempty
  let _ := x.finite
  have := x.inhabited
  rw [← pr_fst (Ω' := x.Pad)]
  refine (pr_mono (Q := x.test) fun ω h => h ω.2).trans ?_
  rw [← pr_equiv x.split.symm]
  apply pr_prod_le
  intro p
  simp only [test, Equiv.apply_symm_apply]
  by_cases ready : Disjoint (x.left p) (x.right p) ∧
      (widths i).get d.succ ≤ #(x.left p) ∧ (widths i).get d.succ ≤ #(x.right p)
  · obtain ⟨hd, hl, hr⟩ := ready
    refine le_trans (pr_mono fun _ h => h.2) ?_
    exact (pr_cntS_le id (by intro r; simp [Finset.filter_eq']) _ _ hd hl hr).trans (pair_bound i d)
  · simp [pr, ready]
    positivity

/-- Uniform upper bound over any subset of the priced positions. Each
site may use its own split of the same sample space. -/
theorem any_short_le (sites : Finset Site) (x : (j : sites) → Draw i j.val.1 Ω) :
    pr (fun ω => ∃ j, (x j).short ω) ≤
      255 * (1023 / 2 ^ (exponent i + 10)) := by
  have h := pr_exists univ (fun j => (x j).short) _ fun j _ => (x j).short_le
  simp only [mem_univ, true_and, card_univ, Fintype.card_coe] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast (card_le_univ sites).trans_eq site_count

/-- An application must cover the actual failure event. The match-count
budget has room for an incomplete-block remainder in addition to the
priced positions. The allowance for other failures stays separate. -/
structure Cover (i : Fin 3) (fail : Ω → Prop) where
  sites : Finset Site
  draws : (j : sites) → Draw i j.val.1 Ω
  remainder : Ω → Prop
  remainder_le : pr remainder ≤ 1 / 2 ^ 87
  other : Ω → Prop
  other_le : pr other ≤ 1 / 2 ^ 86
  covers : ∀ ω, fail ω → ((∃ j, (draws j).short ω) ∨ remainder ω) ∨ other ω

variable {fail : Ω → Prop}

theorem Cover.priced_le (h : Cover i fail) :
    pr (fun ω => (∃ j, (h.draws j).short ω) ∨ h.remainder ω) ≤
      1 / 2 ^ (exponent i - 8) := by
  refine (pr_or _ _).trans ((add_le_add (any_short_le h.sites h.draws) h.remainder_le).trans ?_)
  fin_cases i <;> norm_num [exponent]

theorem Cover.loss_le (h : Cover i fail) : pr fail ≤ (loss (i.val + 1) : ℝ) := by
  refine (pr_mono h.covers).trans ((pr_or _ _).trans ?_)
  refine (add_le_add h.priced_le h.other_le).trans ?_
  fin_cases i <;> norm_num [exponent, loss]

/-- Replace the shortage allowance in the count-screen calculation by
the probability of a covered event, with the root width as offer count. -/
theorem Cover.search_le (h : Cover i fail) {c : ℕ} (hc : c < newCT (i.val + 1)) :
    let l := i.val + 1
    let ok := selectedDraws (layer l) (newCT l) c
    pr fail + (missFraction (range (2^144)) ok ((widths i).get 0) : ℝ) +
      (missFraction (allDraws (layer l) (newCT l) c) ok 14 : ℝ) ≤
        (((data l).share / 10000 : ℚ) / 2 ^ bits l : ℚ) := by
  dsimp only
  rw [root_offers]
  refine (add_le_add_left (add_le_add_left h.loss_le _) _).trans ?_
  have step := Rat.cast_le (K := ℝ) |>.mpr (search_bound (by omega) hc)
  rw [Rat.cast_add, Rat.cast_add] at step
  exact step

section reduction
variable {m N a : ℕ}

/-- Within each complete block of m raw values, swap the residue with
an independent uniform pad. Leave the incomplete final block alone. -/
private def swapResidue (hm : 0 < m) (x : Fin N × Fin m) : Fin N × Fin m :=
  if h : x.1.val / m < N / m then
    (⟨x.1.val / m * m + x.2.val, by
      calc
        _ < x.1.val / m * m + m := Nat.add_lt_add_left x.2.isLt _
        _ = (x.1.val / m + 1) * m := (Nat.succ_mul _ _).symm
        _ ≤ N / m * m := Nat.mul_le_mul_right m h
        _ ≤ N := Nat.div_mul_le_self _ _⟩, ⟨x.1.val % m, Nat.mod_lt _ hm⟩)
  else x

private theorem swap_twice (hm : 0 < m) :
    Function.Involutive (swapResidue (N := N) hm) := by
  rintro ⟨v, z⟩
  by_cases h : v.val / m < N / m
  · have eq : (v.val / m * m + z.val) / m = v.val / m := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt z.isLt, zero_add]
    have hr : (v.val / m * m + z.val) % m = z.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt z.isLt]
    simp only [swapResidue, h, dif_pos, eq]
    exact Prod.ext (Fin.ext (Nat.div_add_mod' _ _)) (Fin.ext hr)
  · simp [swapResidue, h]

private def padded (hm : 0 < m) :
    Equiv.Perm ((Fin a → Fin N) × (Fin a → Fin m)) :=
  let e := Equiv.arrowProdEquivProdArrow (Fin a) (fun _ => Fin N) (fun _ => Fin m)
  let swap := (swap_twice (N := N) hm).toPerm _
  e.symm.trans (((Equiv.refl _).arrowCongr swap).trans e)

/-- An instance for fresh draws of any positive range, including powers
of two. Each site may select different addresses on the same raw tape. -/
def residueDraw (i : Fin 3) (d : Fin 8) (hN : 0 < N)
    (I J : Finset (Fin a)) : Draw i d (Fin a → Fin N) :=
  let b := (moduli i).get d
  { Prefix := Fin a → Fin N
    prefixFinite := inferInstance
    prefixNonempty := ⟨fun _ => ⟨0, hN⟩⟩
    addresses := a
    Pad := Fin a → Fin b
    finite := inferInstance
    inhabited := ⟨fun _ => ⟨0, modulus_pos i d⟩⟩
    split := padded (modulus_pos i d)
    left := fun _ => I
    right := fun _ => J }

/-- At an address in a complete block the padded read recovers the
raw residue, for every padding value. -/
theorem residueDraw_at (i : Fin 3) (d : Fin 8) (hN : 0 < N)
    (I J : Finset (Fin a)) (ω : Fin a → Fin N) (z : Fin a → Fin ((moduli i).get d))
    (t : Fin a) (ok : (ω t).val / (moduli i).get d < N / (moduli i).get d) :
    (((residueDraw i d hN I J).split (ω, z)).2 t).val = (ω t).val % (moduli i).get d := by
  change (swapResidue (modulus_pos i d) (ω t, z t)).2.val = _
  simp only [swapResidue, dif_pos ok]

/-- Only selected addresses have to lie in complete blocks. Their
residues then agree with the padded sample for every pad value. -/
theorem short_of_residues (i : Fin 3) (d : Fin 8) (hN : 0 < N)
    (I J : Finset (Fin a)) (hd : Disjoint I J)
    (hl : (widths i).get d.succ ≤ #I) (hr : (widths i).get d.succ ≤ #J)
    (ω : Fin a → Fin N) :
    let b := (moduli i).get d
    (∀ t ∈ I ∪ J, (ω t).val / b < N / b) →
    cntS (fun v : Fin N => v.val % b) I J ω < (widths i).get d.castSucc →
    (residueDraw i d hN I J).short ω := by
  intro b good short z
  refine ⟨⟨hd, hl, hr⟩, lt_of_le_of_lt (card_le_card ?_) short⟩
  have eq (t) (ht : t ∈ I ∪ J) :
      (((residueDraw i d hN I J).split (ω, z)).2 t).val = (ω t).val % b :=
    residueDraw_at i d hN I J ω z t (good t ht)
  intro p hp
  obtain ⟨pair, matchEq⟩ := mem_filter.mp hp
  obtain ⟨l, r⟩ := mem_product.mp pair
  refine mem_filter.mpr ⟨pair, ?_⟩
  change (ω p.1).val % b = (ω p.2).val % b
  rw [← eq _ (mem_union_left _ l), ← eq _ (mem_union_right _ r)]
  exact congrArg Fin.val matchEq

/-- An address in the incomplete final block needs a separate charge. -/
theorem residue_short_le (i : Fin 3) (d : Fin 8) (hN : 0 < N)
    (I J : Finset (Fin a)) (hd : Disjoint I J)
    (hl : (widths i).get d.succ ≤ #I) (hr : (widths i).get d.succ ≤ #J) :
    let b := (moduli i).get d
    pr (fun ω : Fin a → Fin N =>
      (∀ t ∈ I ∪ J, (ω t).val / b < N / b) ∧
      cntS (fun v : Fin N => v.val % b) I J ω < (widths i).get d.castSucc) ≤
        1023 / 2 ^ (exponent i + 10) := by
  refine le_trans (pr_mono ?_) (residueDraw i d hN I J).short_le
  exact fun ω h => short_of_residues i d hN I J hd hl hr ω h.1 h.2

/-- One coordinate is in the final incomplete block with probability
at most b/N. The offset in that block has fewer than b possibilities. -/
theorem incomplete_coord (hN : 0 < N) (hm : 0 < m) (t : Fin a) :
    pr (fun ω : Fin a → Fin N => ¬(ω t).val / m < N / m) ≤
      (m : ℝ) * (1 / N) := by
  have : NeZero N := ⟨hN.ne'⟩
  let v := fun j => Fin.ofNat N (N / m * m + j)
  have point (j : ℕ) : pr (fun ω : Fin a → Fin N => ω t = v j) ≤ 1 / N := by
    have h := pr_coord t (fun _ => v j) (fun _ => True) (fun _ _ => rfl) (fun _ _ => Iff.rfl)
    simp only [and_true, Fintype.card_fin] at h
    rw [h]
    exact div_le_div_of_nonneg_right (pr_le_one _) (by positivity)
  have u := pr_exists (range m) (fun j (ω : Fin a → Fin N) => ω t = v j) _ fun j _ => point j
  rw [card_range] at u
  refine le_trans (pr_mono ?_) u
  intro ω bad
  refine ⟨(ω t).val % m, mem_range.mpr (Nat.mod_lt _ hm), Fin.ext ?_⟩
  have eq : N / m = (ω t).val / m :=
    le_antisymm (le_of_not_gt bad) (Nat.div_le_div_right (ω t).isLt.le)
  unfold v
  rw [Fin.val_ofNat, eq, Nat.div_add_mod', Nat.mod_eq_of_lt (ω t).isLt]

/-- A pair of fixed, disjoint address sets of the certified widths. -/
structure Fixed (i : Fin 3) (d : Fin 8) (a : ℕ) where
  left : Finset (Fin a)
  right : Finset (Fin a)
  disjoint : Disjoint left right
  left_size : #left = (widths i).get d.succ
  right_size : #right = (widths i).get d.succ

def Fixed.incomplete (x : Fixed i d a) (ω : Fin a → Fin N) : Prop :=
  let b := (moduli i).get d
  ∃ t ∈ x.left ∪ x.right, ¬(ω t).val / b < N / b

def Fixed.short (x : Fixed i d a) (ω : Fin a → Fin N) : Prop :=
  cntS (fun v : Fin N => v.val % (moduli i).get d) x.left x.right ω <
    (widths i).get d.castSucc

private theorem Fixed.incomplete_le (x : Fixed i d a) (hN : 0 < N) :
    pr (fun ω : Fin a → Fin N => x.incomplete ω) ≤ 2^15 * (2^9 * (1 / N)) := by
  have bounds : ∀ i : Fin 3, ∀ d : Fin 8,
      (widths i).get d.succ ≤ 10988 ∧ (moduli i).get d ≤ 2^9 := by decide
  obtain ⟨hw, hb⟩ := bounds i d
  have hc : #(x.left ∪ x.right) ≤ 2^15 := by
    refine (card_union_le _ _).trans ?_
    rw [x.left_size, x.right_size]
    omega
  refine (pr_exists (x.left ∪ x.right)
    (fun t (ω : Fin a → Fin N) => ¬(ω t).val / (moduli i).get d < N / (moduli i).get d)
    _ fun t _ => incomplete_coord hN (modulus_pos i d) t).trans ?_
  gcongr <;> exact_mod_cast ‹_›

/-- Across the entire tree this gives at most 2⁻⁸⁸ at 120 bits, or
2⁻⁸⁷ at 119 bits. Address sets may overlap across sites. -/
theorem Fixed.any_incomplete_le (sites : Finset Site)
    (x : (j : sites) → Fixed i j.val.1 a) (k : ℕ) (hN : 2^k ≤ N) :
    pr (fun ω : Fin a → Fin N => ∃ j, (x j).incomplete ω) ≤
      (2 : ℝ)^32 / 2^k := by
  have pos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have h := pr_exists univ (fun j => (x j).incomplete) _ fun j _ => (x j).incomplete_le pos
  simp only [mem_univ, true_and, card_univ, Fintype.card_coe] at h
  have hc : #sites ≤ 2^8 := (card_le_univ sites).trans (site_count.le.trans (by decide))
  refine h.trans ?_
  calc
    _ ≤ (2 : ℝ)^8 * (2^15 * (2^9 * (1 / 2^k))) := by
      gcongr <;> exact_mod_cast ‹_›
    _ = _ := by ring

/-- The incomplete-block charge fits beside the full separate 2⁻⁸⁶
allowance. This supplies a cover for the unconditioned modulo tests. -/
def Fixed.cover (sites : Finset Site) (x : (j : sites) → Fixed i j.val.1 a)
    (hN : 2^119 ≤ N) (fail other : (Fin a → Fin N) → Prop)
    (other_le : pr other ≤ 1 / 2^86)
    (covers : ∀ ω, fail ω → (∃ j, (x j).short ω) ∨ other ω) : Cover i fail where
  sites := sites
  draws := fun j => residueDraw i _ (lt_of_lt_of_le (by positivity) hN)
    (x j).left (x j).right
  remainder := fun ω => ∃ j, (x j).incomplete ω
  remainder_le := (Fixed.any_incomplete_le sites x 119 hN).trans (by norm_num)
  other := other
  other_le := other_le
  covers := by
    intro ω h
    rcases covers ω h with ⟨j, short⟩ | rest
    · left
      by_cases bad : (x j).incomplete ω
      · exact Or.inr ⟨j, bad⟩
      refine Or.inl ⟨j, short_of_residues i _ _ _ _ (x j).disjoint
        (x j).left_size.ge (x j).right_size.ge ω ?_ short⟩
      exact fun t ht => of_not_not fun h => bad ⟨t, ht, h⟩
    · exact Or.inr rest

/-- An unconditional bound on the union of the fixed-set modulo tests,
including incomplete final blocks. No assumptions about the signer. -/
theorem Fixed.any_short_le (sites : Finset Site) (x : (j : sites) → Fixed i j.val.1 a)
    (hN : 2^119 ≤ N) :
    pr (fun ω : Fin a → Fin N => ∃ j, (x j).short ω) ≤
      1 / 2 ^ (exponent i - 8) := by
  let h := Fixed.cover sites x hN (fun ω => ∃ j, (x j).short ω) (fun _ => False)
    (by simp [pr]) (fun _ hs => Or.inl hs)
  refine (pr_mono ?_).trans h.priced_le
  intro ω hs
  exact (h.covers ω hs).resolve_right id

end reduction

#print axioms root_offers
#print axioms pair_bound
#print axioms site_count
#print axioms Draw.short_le
#print axioms any_short_le
#print axioms Cover.priced_le
#print axioms Cover.loss_le
#print axioms Cover.search_le
#print axioms residueDraw_at
#print axioms incomplete_coord
#print axioms short_of_residues
#print axioms residue_short_le
#print axioms Fixed.any_incomplete_le
#print axioms Fixed.cover
#print axioms Fixed.any_short_le
end Uniform2752.JoinTails
