import Uniform2752LargeFirstPaddedPool

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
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
#print axioms Rank.eval_permute
#print axioms Tariff.reorder_sum
#print axioms Tariff.ordered_pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
