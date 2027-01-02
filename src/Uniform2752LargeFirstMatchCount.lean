import Uniform2752LargeFirstUnusedBits
import Uniform2752LargeFirstTapePool
import Mathlib.Tactic.FinCases
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Rank

theorem atom_pad {n : ℕ} (ys : Fin n → Digits) (b : Fin 4 → Bool)
    (L : Law) (f : Option (Fin 4)) (i h : FirstState) (m : Fin 15) (fee : Miss → ℚ)
    (u : Fin (m.val - must f) → Fin 4 → Bool) (v : Fin 4 → Bool) (x : Atoms n L f i m) :
    atom ys b L f i h m fee (x.1,padSamples (f := f) u v x.2) =
      atom ys b L f i h m fee x := by
  simp only [atom,eval_pad]

end Rank

namespace Tariff
open Contacts Paths Batch Cases

abbrev Pads (t : Timeline) (c : Change) :=
  (z : Fin 11) → (Fin ((t.arrivals z).val - must (compulsory c z)) → Fin 4 → Bool) × (Fin 4 → Bool)

def padHistory (p : Tariff) (k : Fin 3) (t : Timeline) (c : Change) (a : Pads t c)
    (x : p.History k t c) : p.History k t c :=
  fun z => ((x z).1,Rank.padSamples (f := compulsory c z) (a z).1 (a z).2 (x z).2)

theorem pad_involutive (p : Tariff) (k : Fin 3) (t : Timeline) (c : Change) (a : Pads t c) :
    Function.Involutive (p.padHistory k t c a) := by
  intro x
  funext z
  exact Prod.ext rfl (Rank.samples_twice (f := compulsory c z) (a z).1 (a z).2 (x z).2)

def padEquiv (p : Tariff) (k : Fin 3) (t : Timeline) (c : Change) (a : Pads t c) :
    Equiv.Perm (p.History k t c) where
  toFun := p.padHistory k t c a
  invFun := p.padHistory k t c a
  left_inv := p.pad_involutive k t c a
  right_inv := p.pad_involutive k t c a

theorem pad_cost (p : Tariff) (k : Fin 3) (q j : ℕ) (t : Timeline) (n : ℕ)
    (w : Path) (c : Change) (a : Pads t c) (x : p.History k t c) :
    p.shiftCost k q j t n w c (p.padHistory k t c a x) = p.shiftCost k q j t n w c x := by
  unfold shiftCost
  refine congrArg (fun y => y * p.shiftFactor k q t n) (prod_congr rfl fun z _ => ?_)
  let s := (p.rates k).slots p.initial j z
  exact Rank.atom_pad (Rank.digitsAt z) (targetDirs w z) s.law (compulsory c z)
    (t.state z.castSucc) (t.state z.succ) (t.arrivals z)
    (s.toll j z (t.state z.castSucc) (t.state z.succ) (erased c z))
    (a z).1 (a z).2 (x z)

theorem pad_sum (p : Tariff) (k : Fin 3) (q j : ℕ) (t : Timeline) (n : ℕ)
    (w : Path) (c : Change) (a : Pads t c) (P : p.History k t c → Prop) :
    (∑ x with P (p.padHistory k t c a x), p.shiftCost k q j t n w c x) =
      ∑ x with P x, p.shiftCost k q j t n w c x := by
  rw [sum_filter,sum_filter]
  let F := fun x => if P x then p.shiftCost k q j t n w c x else 0
  refine Eq.trans ?_ (Equiv.sum_comp (p.padEquiv k t c a) F)
  refine sum_congr rfl fun x _ => ?_
  change _ = if P (p.padHistory k t c a x) then
    p.shiftCost k q j t n w c (p.padHistory k t c a x) else 0
  rw [pad_cost]

end Tariff
namespace Tariff
open Contacts Paths Batch Cases Donor Ordering Refresh
open _root_.Alias29.Digest (Ticket)

/-- A tape may be split among several choices of its unused bits. -/
theorem padded_pool {q : ℕ} {I : Type} (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline)
    (r : Ticket) (n : ℕ) (c : Change) (D : Finset I)
    (v : I → Fin q → Tape45 (Event.width k)) (labels : I → Fin 11 → Option (Fin q))
    (a : I → Pads t c) (weight : I → ℚ) (weight0 : ∀ i ∈ D, 0 ≤ weight i)
    (counts : ∀ i ∈ D, tapeCounts (bundle45 k (v i)) (Event.path k r) t)
    (fits : ∀ i ∈ D, ∀ z, let C := sameSite (bundle45 k (v i)) (Event.path k r) z;
      (∀ l, labels i z = some l → l ∈ freshSet C) ∧
      (labels i z).map (turn C) = compulsory c z ∧
      ∀ l ∈ freshSet C, turn C l ∈ ((p.rates k).law z).support)
    (budget : ∀ x, (∑ i ∈ D with p.compatible k t r (v i) c (labels i)
      (p.padHistory k t c (a i) x), weight i) ≤ 1) :
    (∑ i ∈ D, weight i * ∑ u : Pool (Option (Fin q)) Ranks,
        (∏ z, p.directionFee k j t c z (tapeMask (bundle45 k (v i)) (Event.path k r) u z)) *
          p.shiftFactor k q t n) ≤
      (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) *
        ∑ x, p.shiftCost k q j t n (Event.path k r) c x := by
  refine pool_histories D (fun i x => p.compatible k t r (v i) c (labels i)
    (p.padHistory k t c (a i) x)) weight _ _ _ (by positivity)
    (p.shiftCost_nonneg k q j t n (Event.path k r) c) weight0 ?_ budget
  intro i hi
  rw [p.pad_sum k q j t n (Event.path k r) c (a i) (p.compatible k t r (v i) c (labels i))]
  exact p.direction_charge k j t r (v i) n c (labels i) (counts i hi) (fits i hi)

end Tariff
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Rank

theorem run_counts {X : Type} {m : ℕ} (g : X → Run) (w : Fin m → X) :
    (readRuns (fun _ => g) w).count = ∑ j, (g (w j)).carry.toNat := by
  induction m with
  | zero => simp [readRuns]
  | succ m ih =>
    rw [readRuns,Fin.sum_univ_succ]
    simp only [attach,ih]

theorem run_misses {X : Type} {m : ℕ} (g : X → Run) (w : Fin m → X) (i : Fin 4) :
    i ∈ (readRuns (fun _ => g) w).miss ↔ ∀ j, i ∈ (g (w j)).miss := by
  induction m with
  | zero => simp [readRuns]
  | succ m ih =>
    rw [readRuns,Fin.forall_fin_succ]
    simp only [attach,mem_inter,ih]

theorem eval_permute {n c m : ℕ} (ys : Fin n → Digits) (t : Digits) (b : Fin 4 → Bool)
    (S : Miss) (f : Option (Fin 4)) (x : Samples n S f c m) (e : Equiv.Perm (Fin m)) :
    evaluate ys t b S f (x.1,x.2.1 ∘ e,x.2.2) = evaluate ys t b S f x := by
  let g := readArr ys t b S
  have mc : (readRuns (fun _ => g) (x.2.1 ∘ e)).miss = (readRuns (fun _ => g) x.2.1).miss := by
    ext i
    rw [run_misses,run_misses]
    constructor
    · intro h j
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h (e.symm j)
    exact fun h j => h (e j)
  have cnt : (readRuns (fun _ => g) (x.2.1 ∘ e)).count = (readRuns (fun _ => g) x.2.1).count := by
    rw [run_counts,run_counts]
    exact Equiv.sum_comp e (fun j => (g (x.2.1 j)).carry.toNat)
  unfold g at mc cnt
  simp only [evaluate,mc,cnt]

end Rank
namespace Rank

theorem atom_permute {n : ℕ} (ys : Fin n → Digits) (b : Fin 4 → Bool)
    (L : Law) (f : Option (Fin 4)) (i h : FirstState) (m : Fin 15) (fee : Miss → ℚ)
    (e : Equiv.Perm (Fin (m.val - must f))) (x : Atoms n L f i m) :
    atom ys b L f i h m fee (x.1,x.2.1,x.2.2.1 ∘ e,x.2.2.2) =
      atom ys b L f i h m fee x := by
  unfold atom
  dsimp only
  rw [eval_permute ys (ys x.1) b L.support f x.2 e]

end Rank
namespace Tariff
open Contacts Paths Batch Cases

abbrev Orders (t : Timeline) (c : Change) :=
  (z : Fin 11) → Equiv.Perm (Fin ((t.arrivals z).val - must (compulsory c z)))

def reorder (p : Tariff) (k : Fin 3) (t : Timeline) (c : Change) (e : Orders t c)
    (x : p.History k t c) : p.History k t c :=
  fun z => ((x z).1,(x z).2.1,(x z).2.2.1 ∘ e z,(x z).2.2.2)

def orderEquiv (p : Tariff) (k : Fin 3) (t : Timeline) (c : Change) (e : Orders t c) :
    Equiv.Perm (p.History k t c) where
  toFun := p.reorder k t c e
  invFun := p.reorder k t c (fun z => (e z).symm)
  left_inv x := by
    funext z
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
    exact congrArg (x z).2.2.1 ((e z).apply_symm_apply i)
  right_inv x := by
    funext z
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
    exact congrArg (x z).2.2.1 ((e z).symm_apply_apply i)

theorem reorder_cost (p : Tariff) (k : Fin 3) (q j : ℕ) (t : Timeline) (n : ℕ)
    (w : Path) (c : Change) (e : Orders t c) (x : p.History k t c) :
    p.shiftCost k q j t n w c (p.reorder k t c e x) = p.shiftCost k q j t n w c x := by
  unfold shiftCost
  refine congrArg (fun y => y * p.shiftFactor k q t n) (prod_congr rfl fun z _ => ?_)
  let s := (p.rates k).slots p.initial j z
  exact Rank.atom_permute (Rank.digitsAt z) (targetDirs w z) s.law (compulsory c z)
    (t.state z.castSucc) (t.state z.succ) (t.arrivals z)
    (s.toll j z (t.state z.castSucc) (t.state z.succ) (erased c z))
    (e z) (x z)

theorem reorder_sum (p : Tariff) (k : Fin 3) (q j : ℕ) (t : Timeline) (n : ℕ)
    (w : Path) (c : Change) (e : Orders t c) (P : p.History k t c → Prop) :
    (∑ x with P (p.reorder k t c e x), p.shiftCost k q j t n w c x) =
      ∑ x with P x, p.shiftCost k q j t n w c x := by
  rw [sum_filter,sum_filter]
  let F := fun x => if P x then p.shiftCost k q j t n w c x else 0
  refine Eq.trans ?_ (Equiv.sum_comp (p.orderEquiv k t c e) F)
  refine sum_congr rfl fun x _ => ?_
  change _ = if P (p.reorder k t c e x) then
    p.shiftCost k q j t n w c (p.reorder k t c e x) else 0
  rw [reorder_cost]

end Tariff
namespace Tariff
open Contacts Paths Batch Cases Donor Ordering Refresh
open _root_.Alias29.Digest (Ticket)

/-- Split each tape among orders of additional arrivals and unused prefixes. -/
theorem ordered_pool {q : ℕ} {I : Type} (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline)
    (r : Ticket) (n : ℕ) (c : Change) (D : Finset I)
    (v : I → Fin q → Tape45 (Event.width k)) (labels : I → Fin 11 → Option (Fin q))
    (e : I → Orders t c) (a : I → Pads t c) (weight : I → ℚ) (weight0 : ∀ i ∈ D, 0 ≤ weight i)
    (counts : ∀ i ∈ D, tapeCounts (bundle45 k (v i)) (Event.path k r) t)
    (fits : ∀ i ∈ D, ∀ z, let C := sameSite (bundle45 k (v i)) (Event.path k r) z;
      (∀ l, labels i z = some l → l ∈ freshSet C) ∧
      (labels i z).map (turn C) = compulsory c z ∧
      ∀ l ∈ freshSet C, turn C l ∈ ((p.rates k).law z).support)
    (budget : ∀ x, (∑ i ∈ D with p.compatible k t r (v i) c (labels i)
      (p.padHistory k t c (a i) (p.reorder k t c (e i) x)), weight i) ≤ 1) :
    (∑ i ∈ D, weight i * ∑ u : Pool (Option (Fin q)) Ranks,
        (∏ z, p.directionFee k j t c z (tapeMask (bundle45 k (v i)) (Event.path k r) u z)) *
          p.shiftFactor k q t n) ≤
      (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) *
        ∑ x, p.shiftCost k q j t n (Event.path k r) c x := by
  refine pool_histories D (fun i x => p.compatible k t r (v i) c (labels i)
    (p.padHistory k t c (a i) (p.reorder k t c (e i) x))) weight _ _ _ (by positivity)
    (p.shiftCost_nonneg k q j t n (Event.path k r) c) weight0 ?_ budget
  intro i hi
  rw [p.reorder_sum k q j t n (Event.path k r) c (e i)
    (fun x => p.compatible k t r (v i) c (labels i) (p.padHistory k t c (a i) x))]
  rw [p.pad_sum k q j t n (Event.path k r) c (a i) (p.compatible k t r (v i) c (labels i))]
  exact p.direction_charge k j t r (v i) n c (labels i) (counts i hi) (fits i hi)

end Tariff
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Tariff

theorem average_histories {I H J : Type} [Fintype H] [Fintype J] [Nonempty J]
    (D : Finset I) (fits : I → J → H → Prop)
    (weight bill : I → ℚ) (price : H → ℚ) (scale : ℚ)
    (scale0 : 0 ≤ scale) (price0 : ∀ x, 0 ≤ price x)
    (weight0 : ∀ i ∈ D, 0 ≤ weight i)
    (localBill : ∀ i ∈ D, ∀ a, bill i ≤ scale * ∑ x with fits i a x, price x)
    (budget : ∀ x, (∑ i ∈ D, weight i * ((univ.filter fun a => fits i a x).card : ℚ)) ≤
      (Fintype.card J : ℚ)) :
    (∑ i ∈ D, weight i * bill i) ≤ scale * ∑ x, price x := by
  have card0 : 0 < (Fintype.card J : ℚ) := by exact_mod_cast Fintype.card_pos
  let E := D ×ˢ (univ : Finset J)
  let W := fun y : I × J => weight y.1 / (Fintype.card J : ℚ)
  have cap (x : H) : (∑ y ∈ E with fits y.1 y.2 x, W y) ≤ 1 := by
    unfold W E
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv,div_le_iff₀ card0,one_mul,sum_filter,sum_product]
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (budget x)
    dsimp only
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have eq : (∑ y ∈ E, W y * bill y.1) = ∑ i ∈ D, weight i * bill i := by
    unfold E W
    rw [sum_product]
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,mul_comm _ (weight i / _),div_mul_cancel₀ _ card0.ne']
  rw [← eq]
  exact pool_histories E (fun y => fits y.1 y.2) W (fun y => bill y.1) price scale
    scale0 price0 (fun y hy => div_nonneg (weight0 y.1 (mem_product.mp hy).1) card0.le)
    (fun y hy => localBill y.1 (mem_product.mp hy).1 y.2) cap

end Tariff
namespace Tariff
open Contacts Paths Batch Cases Donor Ordering Refresh
open _root_.Alias29.Digest (Ticket)

abbrev Shuffle (t : Timeline) (c : Change) := Orders t c × Pads t c

theorem shuffle_card (t : Timeline) (c : Change) :
    Fintype.card (Shuffle t c) =
      (∏ z : Fin 11, ((t.arrivals z).val - must (compulsory c z)).factorial) *
      Fintype.card (Pads t c) := by
  rw [Fintype.card_prod]
  congr 1
  unfold Orders
  rw [Fintype.card_pi]
  simp only [Fintype.card_perm,Fintype.card_fin]

def matchCount {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) : ℕ :=
  (univ.filter fun y : Shuffle t c => p.compatible k t r v c labels
    (p.padHistory k t c y.2 (p.reorder k t c y.1 x))).card

theorem shuffle_pool {q : ℕ} {I : Type} (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline)
    (r : Ticket) (n : ℕ) (c : Change) (D : Finset I)
    (v : I → Fin q → Tape45 (Event.width k)) (labels : I → Fin 11 → Option (Fin q))
    (weight : I → ℚ) (weight0 : ∀ i ∈ D, 0 ≤ weight i)
    (counts : ∀ i ∈ D, tapeCounts (bundle45 k (v i)) (Event.path k r) t)
    (fits : ∀ i ∈ D, ∀ z, let C := sameSite (bundle45 k (v i)) (Event.path k r) z;
      (∀ l, labels i z = some l → l ∈ freshSet C) ∧
      (labels i z).map (turn C) = compulsory c z ∧
      ∀ l ∈ freshSet C, turn C l ∈ ((p.rates k).law z).support)
    (budget : ∀ x, (∑ i ∈ D, weight i * (p.matchCount k t r (v i) c (labels i) x : ℚ)) ≤
      (Fintype.card (Shuffle t c) : ℚ)) :
    (∑ i ∈ D, weight i * ∑ u : Pool (Option (Fin q)) Ranks,
        (∏ z, p.directionFee k j t c z (tapeMask (bundle45 k (v i)) (Event.path k r) u z)) *
          p.shiftFactor k q t n) ≤
      (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) *
        ∑ x, p.shiftCost k q j t n (Event.path k r) c x := by
  letI : Nonempty (Shuffle t c) :=
    ⟨fun _ => Equiv.refl _,fun _ => (fun _ _ => false,fun _ => false)⟩
  refine average_histories D (fun i (y : Shuffle t c) x => p.compatible k t r (v i) c (labels i)
    (p.padHistory k t c y.2 (p.reorder k t c y.1 x))) weight _ _ _ (by positivity)
    (p.shiftCost_nonneg k q j t n (Event.path k r) c) weight0 ?_ budget
  intro i hi y
  rw [p.reorder_sum k q j t n (Event.path k r) c y.1
    (fun x => p.compatible k t r (v i) c (labels i) (p.padHistory k t c y.2 x))]
  rw [p.pad_sum k q j t n (Event.path k r) c y.2 (p.compatible k t r (v i) c (labels i))]
  exact p.direction_charge k j t r (v i) n c (labels i) (counts i hi) (fits i hi)

end Tariff
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Rank

def suffix (r : Fin 5) (a b : Fin 4 → Bool) : Prop :=
  ∀ j : Fin 4, r.val ≤ j.val → a j = b j

def tailSet (r : Fin 5) := univ.filter fun j : Fin 4 => r.val ≤ j.val

theorem tail_size (r : Fin 5) : (tailSet r).card = 4-r.val := by
  fin_cases r <;> decide

theorem prefix_count {n : ℕ} (r : Fin 5) (d : Draw n) (w : Fin 4 → Bool) :
    (univ.filter fun u => (padDraw r u d).2 = w).card =
      if suffix r d.2 w then 2^(4-r.val) else 0 := by
  by_cases h : suffix r d.2 w
  · rw [if_pos h]
    let put (a : ↥(tailSet r) → Bool) (j : Fin 4) : Bool :=
      if hj : j ∈ tailSet r then a ⟨j,hj⟩ else xor (w j) (d.2 j)
    have inj : Function.Injective put := by
      intro a b he
      funext j
      simpa only [put,dif_pos j.property] using congrFun he j.val
    have im : (univ.filter fun u => (padDraw r u d).2 = w) = univ.image put := by
      ext u
      simp only [mem_filter,mem_univ,true_and,mem_image]
      constructor
      · intro eq
        refine ⟨fun j => u j.val,funext fun j => ?_⟩
        by_cases hj : r.val ≤ j.val
        · have hj' : j ∈ tailSet r := mem_filter.mpr ⟨mem_univ _,hj⟩
          simp only [put,dif_pos hj']
        have hj' : j ∉ tailSet r := fun h => hj (mem_filter.mp h).2
        have e : xor (u j) (d.2 j) = w j := by
          simpa only [padDraw,if_pos (Nat.lt_of_not_ge hj)] using congrFun eq j
        simp only [put,dif_neg hj']
        rw [← e]
        cases u j <;> cases d.2 j <;> rfl
      · rintro ⟨a,rfl⟩
        funext j
        by_cases hj : r.val ≤ j.val
        · simpa only [padDraw,if_neg (Nat.not_lt.mpr hj)] using h j hj
        have hj' : j ∉ tailSet r := fun h => hj (mem_filter.mp h).2
        simp only [padDraw,if_pos (Nat.lt_of_not_ge hj),put,dif_neg hj']
        cases w j <;> cases d.2 j <;> rfl
    rw [im,card_image_of_injective _ inj,card_univ,Fintype.card_fun,
      Fintype.card_coe,Fintype.card_bool,tail_size]
  rw [if_neg h,card_eq_zero]
  refine eq_empty_of_forall_notMem fun u hu => h ?_
  intro j hj
  simpa only [padDraw,if_neg (Nat.not_lt.mpr hj)] using congrFun (mem_filter.mp hu).2 j

end Rank
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Rank

theorem same_card {X : Type} [Fintype X] (P Q : X → Prop)
    (a : DecidablePred P) (b : DecidablePred Q) (eq : ∀ x, P x ↔ Q x) :
    (@Finset.filter X P a univ).card = (@Finset.filter X Q b univ).card := by
  apply congrArg Finset.card
  ext x
  rw [@Finset.mem_filter X P a _ _,@Finset.mem_filter X Q b _ _,eq x]

theorem pi_count {B : Type} [Fintype B] [DecidableEq B] {X : B → Type}
    [∀ b, Fintype (X b)] (P : (b : B) → X b → Prop) :
    (univ.filter fun w : (b : B) → X b => ∀ b, P b (w b)).card =
      ∏ b, (univ.filter (P b)).card := by
  let f : (b : B) → X b → ℕ := fun b x => if P b x then 1 else 0
  have cnt (b : B) : (univ.filter (P b)).card = ∑ x, f b x := by
    simp only [f,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  simp_rw [cnt]
  rw [Fintype.prod_sum f]
  have ind (w : (b : B) → X b) :
      (∏ b, f b (w b)) = if ∀ b, P b (w b) then 1 else 0 := by
    split
    · next h => simp [f,h]
    · next h =>
        obtain ⟨b,hb⟩ := not_forall.mp h
        exact prod_eq_zero (mem_univ b) (by simp [f,hb])
  simp only [ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

theorem pair_count {X Y : Type} [Fintype X] [Fintype Y] (P : X → Y → Prop) :
    (univ.filter fun w : X × Y => P w.1 w.2).card =
      ∑ x, (univ.filter (P x)).card := by
  have cnt {B : Type} [Fintype B] (Q : B → Prop) :
      (univ.filter Q).card = ∑ b, if Q b then 1 else 0 := by
    rw [← sum_filter]
    simp
  simp only [cnt,Fintype.sum_prod_type]

end Rank
namespace Rank

theorem pair_product {X Y : Type} [Fintype X] [Fintype Y] (P : X → Prop) (Q : Y → Prop) :
    (univ.filter fun w : X × Y => P w.1 ∧ Q w.2).card =
      (univ.filter P).card * (univ.filter Q).card := by
  rw [← card_product]
  apply congrArg Finset.card
  ext w
  simp only [mem_filter,mem_product,mem_univ,true_and]

def dirMatches {n : ℕ} (r : Fin 5) (x : Draw n) (w : Fin 4 → Bool) :=
  if suffix r x.2 w then 2^(4-r.val) else 0

theorem additional_count {n m : ℕ} {S : Miss} (x : Fin m → ↥S × Draw n)
    (w : Fin m → Fin 4 → Bool) :
    (univ.filter fun a : Fin m → Fin 4 → Bool =>
      ∀ i, (padDraw (x i).1.val.succ (a i) (x i).2).2 = w i).card =
      ∏ i, dirMatches (x i).1.val.succ (x i).2 (w i) := by
  refine Eq.trans ?_ ((pi_count (fun (i : Fin m) (u : Fin 4 → Bool) =>
    (padDraw (x i).1.val.succ u (x i).2).2 = w i)).trans ?_)
  · exact Rank.same_card _ _ _ _ (fun _ => Iff.rfl)
  refine prod_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (prefix_count (x i).1.val.succ (x i).2 (w i))
  exact Rank.same_card _ _ _ _ (fun _ => Iff.rfl)

end Rank
namespace Tariff
open Contacts Paths Batch Cases Donor Ordering Refresh
open _root_.Alias29.Digest (Ticket)

abbrev LocalOrder (t : Timeline) (c : Change) (z : Fin 11) :=
  Equiv.Perm (Fin ((t.arrivals z).val - must (compulsory c z)))

abbrev LocalPad (t : Timeline) (c : Change) (z : Fin 11) :=
  (Fin ((t.arrivals z).val - must (compulsory c z)) → Fin 4 → Bool) × (Fin 4 → Bool)

def blockMatch {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (z : Fin 11) (e : LocalOrder t c z) (a : LocalPad t c z) : Prop :=
  let y := (x z).2
  tracks k r v z (labels z) (L := (p.rates k).law z) (a := compulsory c z)
    (i := t.state z.castSucc) (m := t.arrivals z)
    ((x z).1,Rank.padSamples (f := compulsory c z) a.1 a.2 (y.1,y.2.1 ∘ e,y.2.2))

theorem match_product {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (v : Fin q → Tape45 (Event.width k)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) :
    p.matchCount k t r v c labels x =
      ∏ z, ∑ e, (univ.filter (p.blockMatch k t r v c labels x z e)).card := by
  let P := p.blockMatch k t r v c labels x
  refine Eq.trans ?_ ((Rank.pair_count (fun (e : Orders t c) (a : Pads t c) =>
    ∀ z, P z (e z) (a z))).trans ?_)
  · unfold matchCount
    exact Rank.same_card _ _ _ _ (fun _ => Iff.rfl)
  rw [Fintype.prod_sum (fun z e => (univ.filter (P z e)).card)]
  refine sum_congr rfl fun e _ => ?_
  refine Eq.trans ?_ (Rank.pi_count (fun z => P z (e z)))
  exact Rank.same_card _ _ _ _ (fun _ => Iff.rfl)

end Tariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
