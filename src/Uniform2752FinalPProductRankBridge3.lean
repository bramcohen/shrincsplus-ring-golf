import Uniform2752FinalPProductRankBridge2

/-!
Statement and proofs; built by the lead before landing.

Port of part 3 of carbon-a1 `Uniform2752FinalPProductRanksV2` (lines 1532-1976):
trinomial expansion over finite helper subsets (`subsetTriSum`, carbon §4b). Namespace `Uniform2754.ChainDetailed.Product.RankCert`, on the definitions of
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

/-! #### Trinomial Expansion Over Finite Helper Subsets -/

private local instance kindFiniteV2 : Fintype Reentry.Paired.ChainHistory.Kind :=
  ⟨{.center, .one, .two, .fresh, .older, .free}, fun c => by cases c <;> simp⟩

def OutKind (c : Reentry.Paired.ChainHistory.Kind) : Prop :=
  c = .two ∨ c = .one ∨ c = .center

instance (c : Reentry.Paired.ChainHistory.Kind) : Decidable (OutKind c) := by
  unfold OutKind; infer_instance

def triAt (t : ℤ × ℤ × ℤ) : Reentry.Paired.ChainHistory.Kind → ℤ
  | .two => t.1
  | .one => t.2.1
  | .center => t.2.2
  | _ => 0

/-- Sum over output assignments `y : H → Kind` supported on `S` (`y = .free` outside `S`)
    with `a` two-block exits and `b` one-block exits. -/
def subsetTriSum {H : Type} [Fintype H] [DecidableEq H]
    (S : Finset H) (tri : H → ℤ × ℤ × ℤ) (a b : ℕ) : ℤ :=
  ∑ y : H → Reentry.Paired.ChainHistory.Kind,
    if (∀ x ∈ S, OutKind (y x)) ∧ (∀ x, x ∉ S → y x = .free) ∧
       Reentry.Paired.ChainHistory.population y .two = a ∧
       Reentry.Paired.ChainHistory.population y .one = b then
      ∏ x ∈ S, triAt (tri x) (y x)
    else 0

theorem subsetTriSum_empty {H : Type} [Fintype H] [DecidableEq H]
    (tri : H → ℤ × ℤ × ℤ) (a b : ℕ) :
    subsetTriSum (∅ : Finset H) tri a b = evalPolyAB [(0, 1)] (16 * a + b) := by
  unfold subsetTriSum
  let y₀ : H → Reentry.Paired.ChainHistory.Kind := fun _ => .free
  have hpop2 : Reentry.Paired.ChainHistory.population y₀ .two = 0 := by
    unfold Reentry.Paired.ChainHistory.population
    rw [Finset.card_eq_zero, filter_eq_empty_iff']
    intro _ _; decide
  have hpop1 : Reentry.Paired.ChainHistory.population y₀ .one = 0 := by
    unfold Reentry.Paired.ChainHistory.population
    rw [Finset.card_eq_zero, filter_eq_empty_iff']
    intro _ _; decide
  rw [Finset.sum_eq_single y₀]
  · simp only [y₀, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
      Finset.prod_empty, hpop2, hpop1, evalPolyAB_cons, evalPolyAB_nil, add_zero]
    by_cases hab : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := hab; simp
    · have hne : 0 ≠ 16 * a + b := by omega
      rw [if_neg (by tauto), if_neg hne]
  · intro y _ hne
    refine if_neg ?_
    rintro ⟨_, hall, _, _⟩
    exact hne (funext fun x => hall x (Finset.notMem_empty x))
  · intro hna; exact (hna (Finset.mem_univ y₀)).elim

theorem pop_update_free {H : Type} [Fintype H] [DecidableEq H]
    {y : H → Reentry.Paired.ChainHistory.Kind} {x₀ : H}
    (hx₀ : y x₀ = .free) (c₀ target : Reentry.Paired.ChainHistory.Kind)
    (ht : target ≠ .free) :
    Reentry.Paired.ChainHistory.population (Function.update y x₀ c₀) target =
      Reentry.Paired.ChainHistory.population y target + (if c₀ = target then 1 else 0) := by
  unfold Reentry.Paired.ChainHistory.population
  simp only [card_filter_eq_sum_ite]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀),
    ← Finset.add_sum_erase (s := Finset.univ)
      (f := fun j => if y j = target then 1 else 0) (a := x₀) (Finset.mem_univ x₀)]
  have hrest :
      (∑ j ∈ Finset.univ.erase x₀,
        if Function.update y x₀ c₀ j = target then 1 else 0) =
      ∑ j ∈ Finset.univ.erase x₀, if y j = target then 1 else 0 :=
    Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hrest, Function.update_self, hx₀, if_neg (Ne.symm ht), Nat.zero_add, Nat.add_comm]

theorem subsetTriSum_insert {H : Type} [Fintype H] [DecidableEq H]
    {S : Finset H} {x₀ : H} (hx₀ : x₀ ∉ S)
    (tri : H → ℤ × ℤ × ℤ) {deg : ℕ} (hd14 : deg ≤ 14) {p : PolyAB}
    (hdeg : PolyDeg deg p)
    (hp : ∀ a b, b < 16 → evalPolyAB p (16 * a + b) = subsetTriSum S tri a b)
    {a b : ℕ} (hb16 : b < 16) :
    evalPolyAB (mulTri p (tri x₀).1 (tri x₀).2.1 (tri x₀).2.2) (16 * a + b) =
      subsetTriSum (insert x₀ S) tri a b := by
  rw [evalPolyAB_mulTri, hp a b hb16]
  have hb_term :
      (if 1 ≤ 16 * a + b then (tri x₀).2.1 * evalPolyAB p (16 * a + b - 1) else 0) =
        if 1 ≤ b then (tri x₀).2.1 * subsetTriSum S tri a (b - 1) else 0 := by
    by_cases hb1 : 1 ≤ b
    · have h1 : 1 ≤ 16 * a + b := by omega
      have hsub : 16 * a + b - 1 = 16 * a + (b - 1) := by omega
      rw [if_pos h1, if_pos hb1, hsub, hp a (b - 1) (by omega)]
    · have hb0 : b = 0 := by omega
      subst hb0
      rw [if_neg (show ¬ (1 ≤ 0) by omega)]
      by_cases ha1 : 1 ≤ a
      · rw [if_pos (show 1 ≤ 16 * a + 0 by omega), show 16 * a + 0 - 1 = 16 * (a - 1) + 15 by omega]
        obtain ⟨e1, e2⟩ := nibble_of_pair (a := a - 1) (by norm_num : 15 < 16)
        rw [evalPolyAB_eq_zero_of_gt hdeg (by rw [e1, e2]; omega), mul_zero]
      · rw [if_neg (show ¬ (1 ≤ 16 * a + 0) by omega)]
  have ha_term :
      (if 16 ≤ 16 * a + b then (tri x₀).1 * evalPolyAB p (16 * a + b - 16) else 0) =
        if 1 ≤ a then (tri x₀).1 * subsetTriSum S tri (a - 1) b else 0 := by
    by_cases ha1 : 1 ≤ a
    · rw [if_pos (by omega), if_pos ha1,
        show 16 * a + b - 16 = 16 * (a - 1) + b by omega, hp (a - 1) b hb16]
    · rw [if_neg (by omega), if_neg ha1]
  rw [hb_term, ha_term]
  let part (c₀ : Reentry.Paired.ChainHistory.Kind) : ℤ :=
    ∑ y : H → Reentry.Paired.ChainHistory.Kind,
      if y x₀ = c₀ ∧
         (∀ x ∈ insert x₀ S, OutKind (y x)) ∧ (∀ x, x ∉ insert x₀ S → y x = .free) ∧
         Reentry.Paired.ChainHistory.population y .two = a ∧
         Reentry.Paired.ChainHistory.population y .one = b then
        ∏ x ∈ insert x₀ S, triAt (tri x) (y x)
      else 0
  have hsplit : subsetTriSum (insert x₀ S) tri a b =
      part .center + part .one + part .two := by
    unfold subsetTriSum part
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hall : (∀ x ∈ insert x₀ S, OutKind (y x)) ∧
        (∀ x, x ∉ insert x₀ S → y x = .free) ∧
        Reentry.Paired.ChainHistory.population y .two = a ∧
        Reentry.Paired.ChainHistory.population y .one = b
    · have hout0 : OutKind (y x₀) := hall.1 x₀ (Finset.mem_insert_self x₀ S)
      rcases hout0 with h2 | h1 | hc
      · simp [hall, h2]
      · simp [hall, h1]
      · simp [hall, hc]
    · simp only [hall, and_false, if_false, ite_false, add_zero]
  have hpart_eq : ∀ c₀ : Reentry.Paired.ChainHistory.Kind,
      OutKind c₀ →
      part c₀ =
        (if c₀ = .two then (if 1 ≤ a then (tri x₀).1 * subsetTriSum S tri (a - 1) b else 0)
         else if c₀ = .one then (if 1 ≤ b then (tri x₀).2.1 * subsetTriSum S tri a (b - 1) else 0)
         else (tri x₀).2.2 * subsetTriSum S tri a b) := by
    intro c₀ hc₀
    dsimp only [part]
    let baseSet : Finset (H → Reentry.Paired.ChainHistory.Kind) :=
      Finset.univ.filter fun y' => y' x₀ = .free
    let hitSet : Finset (H → Reentry.Paired.ChainHistory.Kind) :=
      Finset.univ.filter fun y => y x₀ = c₀
    have hsum_hit :
        (∑ y : H → Reentry.Paired.ChainHistory.Kind,
          if y x₀ = c₀ ∧
             (∀ x ∈ insert x₀ S, OutKind (y x)) ∧ (∀ x, x ∉ insert x₀ S → y x = .free) ∧
             Reentry.Paired.ChainHistory.population y .two = a ∧
             Reentry.Paired.ChainHistory.population y .one = b then
            ∏ x ∈ insert x₀ S, triAt (tri x) (y x)
          else 0) =
        ∑ y ∈ hitSet,
          if (∀ x ∈ insert x₀ S, OutKind (y x)) ∧ (∀ x, x ∉ insert x₀ S → y x = .free) ∧
             Reentry.Paired.ChainHistory.population y .two = a ∧
             Reentry.Paired.ChainHistory.population y .one = b then
            ∏ x ∈ insert x₀ S, triAt (tri x) (y x)
          else 0 := by
      rw [sum_filter_eq_sum_ite]
      exact Finset.sum_congr rfl fun y _ => by
        by_cases hy : y x₀ = c₀ <;> simp [hy]
    rw [hsum_hit]
    have hbij :
        (∑ y ∈ hitSet,
          if (∀ x ∈ insert x₀ S, OutKind (y x)) ∧ (∀ x, x ∉ insert x₀ S → y x = .free) ∧
             Reentry.Paired.ChainHistory.population y .two = a ∧
             Reentry.Paired.ChainHistory.population y .one = b then
            ∏ x ∈ insert x₀ S, triAt (tri x) (y x)
          else 0) =
        ∑ y' ∈ baseSet,
          let y := Function.update y' x₀ c₀
          if (∀ x ∈ insert x₀ S, OutKind (y x)) ∧ (∀ x, x ∉ insert x₀ S → y x = .free) ∧
             Reentry.Paired.ChainHistory.population y .two = a ∧
             Reentry.Paired.ChainHistory.population y .one = b then
            ∏ x ∈ insert x₀ S, triAt (tri x) (y x)
          else 0 := by
      symm
      refine Finset.sum_bij (fun y' _ => Function.update y' x₀ c₀) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro y' _
        exact mem_filter_iff.mpr ⟨Finset.mem_univ _, Function.update_self x₀ c₀ y'⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        funext x
        by_cases hx : x = x₀
        · subst hx
          rw [(mem_filter_iff.mp hy₁).2, (mem_filter_iff.mp hy₂).2]
        · have h := congrFun heq x
          rwa [Function.update_of_ne hx, Function.update_of_ne hx] at h
      · intro y hy
        refine ⟨Function.update y x₀ .free,
          mem_filter_iff.mpr ⟨Finset.mem_univ _, Function.update_self x₀ .free y⟩, ?_⟩
        funext x
        by_cases hx : x = x₀
        · subst hx
          rw [Function.update_self, (mem_filter_iff.mp hy).2]
        · rw [Function.update_of_ne hx, Function.update_of_ne hx]
    rw [hbij, sum_filter_eq_sum_ite]
    have hrewrite :
        (∑ y' : H → Reentry.Paired.ChainHistory.Kind,
          if y' x₀ = .free then
            let y := Function.update y' x₀ c₀
            if (∀ x ∈ insert x₀ S, OutKind (y x)) ∧ (∀ x, x ∉ insert x₀ S → y x = .free) ∧
               Reentry.Paired.ChainHistory.population y .two = a ∧
               Reentry.Paired.ChainHistory.population y .one = b then
              ∏ x ∈ insert x₀ S, triAt (tri x) (y x)
            else 0
          else 0) =
        triAt (tri x₀) c₀ *
          ∑ y' : H → Reentry.Paired.ChainHistory.Kind,
            if (∀ x ∈ S, OutKind (y' x)) ∧ (∀ x, x ∉ S → y' x = .free) ∧
               Reentry.Paired.ChainHistory.population y' .two + (if c₀ = .two then 1 else 0) = a ∧
               Reentry.Paired.ChainHistory.population y' .one + (if c₀ = .one then 1 else 0) = b then
              ∏ x ∈ S, triAt (tri x) (y' x)
            else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      by_cases hy'0 : y' x₀ = .free
      · rw [if_pos hy'0]
        have hcond1 :
            ((∀ x ∈ insert x₀ S, OutKind (Function.update y' x₀ c₀ x)) ∧
             (∀ x, x ∉ insert x₀ S → Function.update y' x₀ c₀ x = .free)) ↔
            ((∀ x ∈ S, OutKind (y' x)) ∧ (∀ x, x ∉ S → y' x = .free)) := by
          constructor
          · rintro ⟨hin, hout⟩
            refine ⟨fun x hx => ?_, fun x hx => ?_⟩
            · have hne : x ≠ x₀ := fun e => hx₀ (e ▸ hx)
              simpa [Function.update_of_ne hne] using hin x (Finset.mem_insert_of_mem hx)
            · by_cases he : x = x₀
              · subst he; exact hy'0
              · simpa [Function.update_of_ne he] using
                  hout x (by simp [Finset.mem_insert, he, hx])
          · rintro ⟨hin, hout⟩
            refine ⟨fun x hx => ?_, fun x hx => ?_⟩
            · rcases Finset.mem_insert.mp hx with rfl | hxS
              · simpa using hc₀
              · have hne : x ≠ x₀ := fun e => hx₀ (e ▸ hxS)
                simpa [Function.update_of_ne hne] using hin x hxS
            · have hne : x ≠ x₀ := fun e => hx (e ▸ Finset.mem_insert_self x₀ S)
              have hxS : x ∉ S := fun hS => hx (Finset.mem_insert_of_mem hS)
              simpa [Function.update_of_ne hne] using hout x hxS
        dsimp only
        rw [pop_update_free hy'0 c₀ .two (by decide),
          pop_update_free hy'0 c₀ .one (by decide)]
        have hprod :
            (∏ x ∈ insert x₀ S, triAt (tri x) (Function.update y' x₀ c₀ x)) =
              triAt (tri x₀) c₀ * ∏ x ∈ S, triAt (tri x) (y' x) := by
          rw [Finset.prod_insert hx₀, Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun x hx => by
            rw [Function.update_of_ne (fun (e : x = x₀) => hx₀ (e ▸ hx))]
        by_cases hR : (∀ x ∈ S, OutKind (y' x)) ∧ (∀ x, x ∉ S → y' x = .free) ∧
            Reentry.Paired.ChainHistory.population y' .two + (if c₀ = .two then 1 else 0) = a ∧
            Reentry.Paired.ChainHistory.population y' .one + (if c₀ = .one then 1 else 0) = b
        · have hL : (∀ x ∈ insert x₀ S, OutKind (Function.update y' x₀ c₀ x)) ∧
              (∀ x, x ∉ insert x₀ S → Function.update y' x₀ c₀ x = .free) ∧
              Reentry.Paired.ChainHistory.population y' .two + (if c₀ = .two then 1 else 0) = a ∧
              Reentry.Paired.ChainHistory.population y' .one + (if c₀ = .one then 1 else 0) = b :=
            ⟨(hcond1.mpr ⟨hR.1, hR.2.1⟩).1, (hcond1.mpr ⟨hR.1, hR.2.1⟩).2, hR.2.2⟩
          rw [if_pos hL, if_pos hR, hprod]
        · have hnL : ¬ ((∀ x ∈ insert x₀ S, OutKind (Function.update y' x₀ c₀ x)) ∧
              (∀ x, x ∉ insert x₀ S → Function.update y' x₀ c₀ x = .free) ∧
              Reentry.Paired.ChainHistory.population y' .two + (if c₀ = .two then 1 else 0) = a ∧
              Reentry.Paired.ChainHistory.population y' .one + (if c₀ = .one then 1 else 0) = b) := by
            rintro ⟨h1, h2, h3, h4⟩
            exact hR ⟨(hcond1.mp ⟨h1, h2⟩).1, (hcond1.mp ⟨h1, h2⟩).2, h3, h4⟩
          rw [if_neg hnL, if_neg hR, mul_zero]
      · rw [if_neg hy'0]
        have hnR : ¬ ((∀ x ∈ S, OutKind (y' x)) ∧ (∀ x, x ∉ S → y' x = .free) ∧
            Reentry.Paired.ChainHistory.population y' .two + (if c₀ = .two then 1 else 0) = a ∧
            Reentry.Paired.ChainHistory.population y' .one + (if c₀ = .one then 1 else 0) = b) :=
          fun hR => hy'0 (hR.2.1 x₀ hx₀)
        rw [if_neg hnR, mul_zero]
    rw [hrewrite]
    rcases hc₀ with rfl | rfl | rfl
    · simp only [ite_true, triAt, show (Reentry.Paired.ChainHistory.Kind.two = .one) = False by decide,
        ite_false, Nat.add_zero]
      by_cases ha1 : 1 ≤ a
      · rw [if_pos ha1]
        congr 1
        refine Finset.sum_congr rfl fun y' _ => ?_
        have heq : (Reentry.Paired.ChainHistory.population y' .two + 1 = a) ↔
            (Reentry.Paired.ChainHistory.population y' .two = a - 1) := by omega
        simp only [heq]
        try rfl
      · rw [if_neg ha1]
        have hz : ∀ y' : H → Reentry.Paired.ChainHistory.Kind,
            ¬ (Reentry.Paired.ChainHistory.population y' .two + 1 = a) := by
          intro _; omega
        simp [hz]
    · simp only [show (Reentry.Paired.ChainHistory.Kind.one = .two) = False by decide,
        ite_false, ite_true, triAt, Nat.add_zero]
      by_cases hb1 : 1 ≤ b
      · rw [if_pos hb1]
        congr 1
        refine Finset.sum_congr rfl fun y' _ => ?_
        have heq : (Reentry.Paired.ChainHistory.population y' .one + 1 = b) ↔
            (Reentry.Paired.ChainHistory.population y' .one = b - 1) := by omega
        simp only [heq]
        try rfl
      · rw [if_neg hb1]
        have hz : ∀ y' : H → Reentry.Paired.ChainHistory.Kind,
            ¬ (Reentry.Paired.ChainHistory.population y' .one + 1 = b) := by
          intro _; omega
        simp [hz]
    · simp only [show (Reentry.Paired.ChainHistory.Kind.center = .two) = False by decide,
        show (Reentry.Paired.ChainHistory.Kind.center = .one) = False by decide,
        ite_false, triAt, Nat.add_zero]
      try rfl
  rw [hsplit, hpart_eq .center (Or.inr (Or.inr rfl)),
    hpart_eq .one (Or.inr (Or.inl rfl)), hpart_eq .two (Or.inl rfl)]
  simp only [show (Reentry.Paired.ChainHistory.Kind.center = .two) = False by decide,
    show (Reentry.Paired.ChainHistory.Kind.center = .one) = False by decide,
    show (Reentry.Paired.ChainHistory.Kind.one = .two) = False by decide,
    ite_false, ite_true]

theorem subsetTriSum_union_const {H : Type} [Fintype H] [DecidableEq H]
    (tri : H → ℤ × ℤ × ℤ) (cTri : ℤ × ℤ × ℤ) :
    ∀ (E S₀ : Finset H) {p₀ : PolyAB},
      Disjoint S₀ E →
      S₀.card + E.card ≤ 15 →
      (∀ x ∈ E, tri x = cTri) →
      PolyDeg S₀.card p₀ →
      (∀ a b, b < 16 → evalPolyAB p₀ (16 * a + b) = subsetTriSum S₀ tri a b) →
      PolyDeg (S₀.card + E.card) (powTri E.card cTri.1 cTri.2.1 cTri.2.2 p₀) ∧
        ∀ a b, b < 16 →
          evalPolyAB (powTri E.card cTri.1 cTri.2.1 cTri.2.2 p₀) (16 * a + b) =
            subsetTriSum (S₀ ∪ E) tri a b := by
  intro E
  induction E using Finset.induction_on with
  | empty =>
      intro S₀ p₀ _ _ _ hdeg hp₀
      simpa using ⟨hdeg, hp₀⟩
  | @insert x₀ E hx₀E ih =>
      intro S₀ p₀ hdisj hcard hconst hdeg hp₀
      rw [Finset.card_insert_of_notMem hx₀E] at hcard ⊢
      have hx₀S₀ : x₀ ∉ S₀ :=
        Finset.disjoint_right.mp hdisj (Finset.mem_insert_self x₀ E)
      have hdisj' : Disjoint (insert x₀ S₀) E := by
        rw [Finset.disjoint_insert_left]
        exact ⟨hx₀E, hdisj.mono_right (Finset.subset_insert x₀ E)⟩
      have hcard_ins : (insert x₀ S₀).card = S₀.card + 1 := Finset.card_insert_of_notMem hx₀S₀
      have hdeg1 : PolyDeg (insert x₀ S₀).card
          (mulTri p₀ cTri.1 cTri.2.1 cTri.2.2) := by
        rw [hcard_ins]
        exact polyDeg_mulTri (by omega) hdeg cTri.1 cTri.2.1 cTri.2.2
      have htri_x₀ : tri x₀ = cTri := hconst x₀ (Finset.mem_insert_self x₀ E)
      have hp1 : ∀ a b, b < 16 →
          evalPolyAB (mulTri p₀ cTri.1 cTri.2.1 cTri.2.2) (16 * a + b) =
            subsetTriSum (insert x₀ S₀) tri a b := by
        intro a b hb16
        rw [← htri_x₀]
        exact subsetTriSum_insert hx₀S₀ tri (by omega) hdeg hp₀ hb16
      obtain ⟨hdegF, hevF⟩ := ih (insert x₀ S₀) hdisj'
        (by rw [hcard_ins]; omega)
        (fun x hx => hconst x (Finset.mem_insert_of_mem hx))
        hdeg1 hp1
      rw [hcard_ins, show S₀.card + 1 + E.card = S₀.card + (E.card + 1) by omega] at hdegF
      have hunion : insert x₀ S₀ ∪ E = S₀ ∪ insert x₀ E := by
        ext y
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      rw [hunion] at hevF
      exact ⟨hdegF, hevF⟩

theorem subsetTriSum_eq_coe_sum {H : Type} [Fintype H] [DecidableEq H]
    (P : Finset H) (tri : H → ℤ × ℤ × ℤ) (a b : ℕ) :
    subsetTriSum P tri a b =
      ∑ y : ↥P → Reentry.Paired.ChainHistory.Kind,
        if Reentry.Paired.ChainHistory.population y .two = a ∧
           Reentry.Paired.ChainHistory.population y .one = b then
          ∏ x : ↥P, triAt (tri x.val) (y x)
        else 0 := by
  let extY (y : ↥P → Reentry.Paired.ChainHistory.Kind) (x : H) :
      Reentry.Paired.ChainHistory.Kind :=
    if h : x ∈ P then y ⟨x, h⟩ else .free
  have hpop : ∀ (y : ↥P → Reentry.Paired.ChainHistory.Kind)
      (target : Reentry.Paired.ChainHistory.Kind),
      target ≠ .free →
      Reentry.Paired.ChainHistory.population (extY y) target =
        Reentry.Paired.ChainHistory.population y target := by
    intro y target hnf
    unfold Reentry.Paired.ChainHistory.population
    simp only [card_filter_eq_sum_ite]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun x : H => x ∈ P)]
    have hoff : (∑ x : {x : H // x ∉ P},
        if extY y x.val = target then (1 : ℕ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hx : extY y x.val = .free := dif_neg x.property
      rw [hx, if_neg (Ne.symm hnf)]
    rw [hoff, Nat.add_zero]
    refine Finset.sum_congr (by ext; simp) fun x _ => ?_
    have hx : extY y x.val = y ⟨x.val, x.property⟩ := dif_pos x.property
    rw [hx]
  unfold subsetTriSum
  have hkill_nonOut :
      (∑ y : H → Reentry.Paired.ChainHistory.Kind,
        if (∀ x ∈ P, OutKind (y x)) ∧ (∀ x, x ∉ P → y x = .free) ∧
           Reentry.Paired.ChainHistory.population y .two = a ∧
           Reentry.Paired.ChainHistory.population y .one = b then
          ∏ x ∈ P, triAt (tri x) (y x)
        else 0) =
      ∑ y ∈ Finset.univ.filter (fun y : H → Reentry.Paired.ChainHistory.Kind =>
          ∀ x, x ∉ P → y x = .free),
        if Reentry.Paired.ChainHistory.population y .two = a ∧
           Reentry.Paired.ChainHistory.population y .one = b then
          ∏ x ∈ P, triAt (tri x) (y x)
        else 0 := by
    rw [sum_filter_eq_sum_ite]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hfree : ∀ x, x ∉ P → y x = .free
    · rw [if_pos hfree]
      by_cases hout : ∀ x ∈ P, OutKind (y x)
      · have e : ((∀ x ∈ P, OutKind (y x)) ∧ (∀ x, x ∉ P → y x = .free) ∧
            Reentry.Paired.ChainHistory.population y .two = a ∧
            Reentry.Paired.ChainHistory.population y .one = b) ↔
            (Reentry.Paired.ChainHistory.population y .two = a ∧
              Reentry.Paired.ChainHistory.population y .one = b) :=
          ⟨fun h => h.2.2, fun h => ⟨hout, hfree, h⟩⟩
        simp only [e]
      · have hn : ¬ ((∀ x ∈ P, OutKind (y x)) ∧ (∀ x, x ∉ P → y x = .free) ∧
            Reentry.Paired.ChainHistory.population y .two = a ∧
            Reentry.Paired.ChainHistory.population y .one = b) := fun h => hout h.1
        rw [if_neg hn]
        split_ifs with hpop_ab
        · symm
          obtain ⟨x₀, hx₀P, hnot⟩ : ∃ x₀ ∈ P, ¬ OutKind (y x₀) := by
            by_contra hall
            exact hout fun x hx => by
              by_contra hnx
              exact hall ⟨x, hx, hnx⟩
          refine Finset.prod_eq_zero hx₀P ?_
          cases hy0 : y x₀ <;> simp [OutKind, hy0] at hnot <;> rfl
        · rfl
    · have hn : ¬ ((∀ x ∈ P, OutKind (y x)) ∧ (∀ x, x ∉ P → y x = .free) ∧
          Reentry.Paired.ChainHistory.population y .two = a ∧
          Reentry.Paired.ChainHistory.population y .one = b) := fun h => hfree h.2.1
      rw [if_neg hn, if_neg hfree]
  rw [hkill_nonOut]
  symm
  refine Finset.sum_bij (fun y _ => extY y) ?_ ?_ ?_ ?_
  · intro y _
    refine mem_filter_iff.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
    dsimp only [extY]
    exact dif_neg hx
  · intro y₁ _ y₂ _ heq
    funext x
    have h := congrFun heq x.val
    dsimp only [extY] at h
    rwa [dif_pos x.property, dif_pos x.property] at h
  · intro y hy
    have hfree := (mem_filter_iff.mp hy).2
    refine ⟨fun x => y x.val, Finset.mem_univ _, funext fun x => ?_⟩
    dsimp only [extY]
    by_cases hx : x ∈ P
    · exact dif_pos hx
    · rw [dif_neg hx, hfree x hx]
  · intro y _
    rw [hpop y .two (by decide), hpop y .one (by decide)]
    split_ifs
    · rw [← Finset.prod_coe_sort P (fun x => triAt (tri x) (extY y x))]
      exact Finset.prod_congr rfl fun x _ => by
        dsimp only [extY]
        rw [dif_pos x.property]
    · rfl

end Uniform2754.ChainDetailed.Product.RankCert
