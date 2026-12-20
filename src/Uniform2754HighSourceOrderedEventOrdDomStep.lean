import Uniform2754HighSourceOrderedEventOrdDomFlags
import Uniform2754HighSourceOrderedEventOrdDomGas
import Uniform2754HighSourceOrderedEventOrdRunsOfSum
import Uniform2754HighSourceOrderedEventOrdLineWireK3
import Uniform2754HighSourceOrderedEventOrdGasPos

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ChildOrder
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable (d : Data)

theorem price_end {S : Finset Site} {l : List ℕ} (hl : curRS S = some l) :
    price d (S.image cc) 2049 = slicePot d.lam d.ks d.xi S d.source l := by
  change runsOf S = some l at hl
  have hn : ¬ IsFull S := by
    intro h
    rw [runsOf_of_full h] at hl
    cases hl
  have hs := runsOf_sum hn hl
  rw [runsOf_of_not_full hn] at hl
  obtain rfl := Option.some.inj hl
  have he : (univ : Finset Coord).image par = univ :=
    eq_univ_of_forall fun x => mem_image.mpr ⟨_,mem_univ _,par_left x⟩
  rw [price, all_visited, bonus_image, win_full, ← prod_image par_inj.injOn,
    he, ← factor_product, prod_const, card_image_cc, slicePot, listPot_eq_pow,
    hs, runsOfZ_length]
  rfl

def activity (x : Coord) (older b : Prop) :=
  d.base x + if b ∨ older then d.kt else 0

def act (P : Finset Coord) (x : Coord) :=
  activity d x (selected P (x-2)) (selected P x)

structure Valid : Prop where
  hu : 0 ≤ d.u
  hx : 1 ≤ d.xi
  hl : 0 ≤ d.lam
  hs : 0 ≤ d.ks
  ht : 0 ≤ d.kt
  hb : ∀ x, 0 ≤ d.base x
  window : ∀ n : ℕ, 4 ≤ n → n < 2049 → d.c+n ∉ d.target

abbrev Bank := Prop → Prop → ℕ → Flags → Mat → Prop

/-- Two fixed wrap bits, two rolling bits and flags for nonemptiness and first contact.
The initial block contains the whole target window. -/
structure Certificate (bank : Bank) : Prop where
  initial : ∀ P : Finset Coord, ∃ M,
    bank (selected P (d.c-2)) (selected P (d.c-1)) 4 (flags d P 4) M ∧
      ∀ i j, total d.c d.u d.xi (act d P) d.target 4 i j ≤ price d P 4 * M i j
  nn : ∀ a b n s M, bank a b n s M → ∀ i j, 0 ≤ M i j
  step : ∀ a b n s M, 4 ≤ n → n < 2049 → bank a b n s M → ∀ bit : Prop,
    ∃ N, bank a b (n+1) (nextFlags d s (d.c+n) bit) N ∧
      ∀ i j, push d.u (activity d (d.c+n) s.older bit) M i j ≤
        fee d s (d.c+n) bit * N i j
  close : ∀ s M, bank s.older s.last 2049 s M → s.seen → tr M ≤ 1

variable {d} {bank : Bank} (hd : Valid d) (cert : Certificate d bank)
include hd

theorem act_nn (P : Finset Coord) (x : Coord) : 0 ≤ act d P x := by
  apply add_nonneg (hd.hb _)
  split
  · exact hd.ht
  · exact le_rfl

theorem price_nn (P : Finset Coord) (n : ℕ) : 0 ≤ price d P n := by
  unfold price
  apply mul_nonneg
  · unfold bonus
    split
    · exact zero_le_one.trans hd.hx
    · exact zero_le_one
  · apply prod_nonneg
    intro x _
    unfold factor
    split_ifs <;> first | exact zero_le_one | exact mul_nonneg hd.hl hd.hs
                        | exact mul_nonneg zero_le_one hd.hs

include cert

theorem cover (P : Finset Coord) {n : ℕ} (lo : 4 ≤ n) (hi : n ≤ 2049) :
    ∃ M, bank (selected P (d.c-2)) (selected P (d.c-1)) n (flags d P n) M ∧
      ∀ i j, total d.c d.u d.xi (act d P) d.target n i j ≤ price d P n * M i j := by
  induction n, lo using Nat.le_induction with
  | base => exact cert.initial P
  | succ n lo ih =>
    obtain ⟨M,hm,hb⟩ := ih (by omega)
    obtain ⟨N,hn,hs⟩ := cert.step _ _ _ _ M lo hi hm (selected P (d.c+n))
    refine ⟨N, by rw [flags_next]; exact hn, ?_⟩
    intro i j
    rw [total_step _ _ _ _ _ hi (hd.window n lo hi), price_next _ _ hi, mul_assoc]
    exact (push_bound hd.hu (act_nn hd P _) le_rfl (cert.nn _ _ _ _ _ hm)
      (price_nn hd P n) hb i j).trans (mul_le_mul_of_nonneg_left (hs i j) (price_nn hd P n))

theorem trace_bound {P : Finset Coord} (hp : P.Nonempty) :
    tr (total d.c d.u d.xi (act d P) d.target 2049) ≤ price d P 2049 := by
  obtain ⟨M,hm,hb⟩ := cover hd cert P (n := 2049) (by decide) le_rfl
  have h : tr M ≤ 1 := by
    apply cert.close (flags d P 2049) M
    · simp only [flags, show ((2049 : ℕ) : Coord) = 0 from ZMod.natCast_self 2049, add_zero] at hm ⊢
      exact hm
    · change (visited d P 2049).Nonempty
      rw [all_visited]
      exact hp
  refine le_trans (b := price d P 2049 * tr M) ?_ (mul_le_of_le_one_right (price_nn hd P _) h)
  unfold tr
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add (hb _ _) (hb _ _)) (hb _ _)

theorem slice_step {B : ℝ} {orph : Site → ℝ} (hB : 0 ≤ B) (ho : ∀ x, 0 ≤ orph x)
    (rootKid : Finset Site)
    (hbase : ∀ x, orph x * B * d.kt + (if x ∈ rootKid then d.kt else 0) ≤ d.base (cc x)) :
    SliceStep d.lam d.ks d.kt d.xi d.u B d.source d.target orph rootKid curRS nxtRS := by
  intro S l hl
  rcases eq_empty_or_nonempty S with he|hne
  · subst S
    rw [curRS_empty] at hl
    have he := Option.some.inj hl
    rw [← he]
    exact sliceStep_empty _ _ _ _ _ _ _ _ _ _ _ _ curRS_empty
  have hle : ∀ x, siteAct d.kt B orph rootKid S x ≤ act d (S.image cc) (cc x) := by
    intro x
    unfold siteAct act activity selected
    simp only [kid_iff]
    apply add_le_add (hbase x)
    split_ifs <;> exact le_rfl
  refine (gas_trace hd.hu hd.hx (act_nn hd (S.image cc))
    (siteAct_nonneg hd.ht hB ho rootKid S) hle d.c d.target).trans ?_
  refine (trace_bound hd cert (hne.image cc)).trans ?_
  rw [price_end d hl]
  exact le_mul_of_one_le_left (slicePot_nonneg hd.hl hd.hs hd.hx _ _ _)
    (gasGam_ge_one hd.hu hd.hx hd.ht hB ho rootKid d.target nxtRS nxtRS_empty)

#print axioms slice_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ChildOrder
