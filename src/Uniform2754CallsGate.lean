import Uniform2754CallsOffers
import Alias29RootMiss

/-! A fresh owner visit on independent 256-bit answers. Retain the exact
refusal ratio up to the last inequality. The carry and allowed ranks may
be chosen from the preceding history, before sampling the fresh tape. -/
namespace Uniform2754.Calls
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Finset BigOperators
open Alias29.Shortage (Node Ans merkleNodeOf rsd bal_rsd share_merkle)
open Alias29.SearchCost Alt131
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

structure Request where
  t : ℕ
  s : Finset ℕ
  carry : t < CT 0
  range : ∀ n ∈ s, n < NX 0
  count : s.card = NS 0

def Request.good (r : Request) := gate 0 r.t r.s
def Request.anyOffer (r : Request) := offer 4 r.t
abbrev Fresh (w : Width) := Expanded Node Ans w

theorem balanced : ∀ b ≤ 9, Bal fun v : Ans => rsd b (merkleNodeOf v) :=
  fun _ h => bal_rsd (by omega)

variable (r : Request) {w : Width}

theorem Request.mean : (𝔼 v, bit r.good v) = ((KH * NS 0 : ℕ) : ℝ) / Tt := by
  have h := gate_mean (i:=4) (by decide) r.carry r.s r.range
  rw [r.count] at h
  exact h

theorem Request.moment (w : Width) :
    (𝔼 a : Fresh w, R ^ (billed merkleNodeOf rsd r.good r.anyOffer a).work) ≤
        (Signing.Sr 0 : ℝ) * R ^ feeAt w :=
  work_moment merkleNodeOf share_merkle rsd balanced r.good r.mean _
    (billed_work merkleNodeOf rsd r.good r.anyOffer)

theorem walk_lost {I : Type} (G A : Ans → Bool) (f : I → Ans) (xs : List I) (k : ℕ) :
    (walk G A f xs k).2 = lost G A f xs k := by
  induction xs generalizing k with
  | nil => simp [walk,lost]
  | cons a xs ih =>
    cases k with
    | zero => simp [walk,lost]
    | succ k => cases hg : G (f a) <;> cases ha : A (f a) <;> simp [walk,lost,hg,ha,ih]

def risk : ℝ := (1-Offer.hit)^mF + Offer.refuse^14

theorem risk_nonneg : 0 ≤ risk := by
  have h : 0 ≤ 1 - Offer.hit := by norm_num [Offer.hit,KH,A,NS]
  exact add_nonneg (pow_nonneg h _) (Even.pow_nonneg (by decide : Even 14) _)

theorem Request.rejection (w : Width) :
    pr (fun p : Tape Node Ans w => Goodn merkleNodeOf rsd (shape w) p.1 ∧
      (outcome merkleNodeOf rsd r.good r.anyOffer p).2) ≤ risk := by
  refine pr_prod_le _ _ fun o => ?_
  by_cases g : Goodn merkleNodeOf rsd (shape w) o
  · simp only [g,true_and]
    have eg : (𝔼 v, bit r.good v) = Offer.hit := by
      rw [r.mean,Offer.hit,Tt,Nat.cast_pow,Nat.cast_ofNat]
    have ea : (𝔼 v, bit r.anyOffer v) = (allHit 4 : ℝ) :=
      offer_mean (i:=4) (by decide) r.carry
    have hy : (allHit 4 : ℝ) ≤ 1 := by exact_mod_cast (offer_check 4 (by decide)).1
    have hxy : Offer.hit ≤ (allHit 4 : ℝ) := by
      norm_num [Offer.hit,allHit,layer,Tt,KH,A,NS,NX]
    have hu : 0 ≤ Offer.refuse := by unfold Offer.refuse; positivity
    have hb : (allHit 4 : ℝ) - Offer.hit ≤ (allHit 4 : ℝ) * Offer.refuse := by
      norm_num [Offer.hit,Offer.refuse,allHit,layer,Tt,KH,A,NS,NX]
    have z := failT_le r.good r.anyOffer (offer_sub 4 r.t r.s) eg ea hy hxy hu hb _
      (Goodn.nodup merkleNodeOf rsd g) 14
    rw [Goodn.len merkleNodeOf rsd g,(profile_eq w).2.1] at z
    refine le_trans ?_ z
    unfold pr
    refine ex_le_ex fun f => ?_
    simp only [outcome,walk_lost,failT,le_refl]
  · simp only [g,false_and]
    simpa [pr] using risk_nonneg

theorem Request.failure (w : Width) :
    prob (fails (w:=w) merkleNodeOf rsd r.good r.anyOffer) ≤ (pL 0 : ℝ) := by
  let bad := flawed (w:=w) merkleNodeOf rsd
  let loss (p : Tape Node Ans w) := Goodn merkleNodeOf rsd (shape w) p.1 ∧
    (outcome merkleNodeOf rsd r.good r.anyOffer p).2
  have bd : pr (fun p : Fresh w => fails merkleNodeOf rsd r.good r.anyOffer p) ≤
      pr bad + pr (fun p : Fresh w => loss p.1) := by
    refine (pr_mono (Q := fun p => bad p ∨ loss p.1) ?_).trans (pr_or _ _)
    intro p h
    simp only [fails,Bool.or_eq_true,decide_eq_true_eq] at h
    unfold bad loss flawed
    unfold flawed at h
    tauto
  rw [pr_fst loss] at bd
  have hw : w.owners = 16 ∨ w.owners = 32 ∨ w.owners = 64 := by cases w <;> decide
  have eq : prob (fails (w:=w) merkleNodeOf rsd r.good r.anyOffer) =
      pr (fun p : Fresh w => fails merkleNodeOf rsd r.good r.anyOffer p) := by
    unfold prob pr
    apply Finset.expect_congr rfl
    intro p _
    split_ifs <;> simp_all
  rw [eq]
  refine (bd.trans (add_le_add (expanded_loss merkleNodeOf share_merkle rsd balanced w)
    (r.rejection w))).trans ?_
  rw [risk,←add_assoc]
  exact (Offer.failure _ hw).1

theorem Request.charge (w : Width) (extra : Fresh w → ℕ)
    (he : ∀ a, extra a ≤ Signing.reserve)
    {s : ℝ} {u : ℚ} (hs : 0 ≤ s) (hc : s ≤ (upperStages u : ℝ)) (hu : 0 ≤ u) :
    stage (billed merkleNodeOf rsd r.good r.anyOffer) extra
      (fails merkleNodeOf rsd r.good r.anyOffer) s u ≤
      ((Signing.z w.row * Signing.fresh u : ℚ) : ℝ) :=
  fresh_charge _ extra _ he (r.moment w) (r.failure w) hs hc hu

#print axioms Request.moment
#print axioms Request.failure
#print axioms Request.charge
end
end Uniform2754.Calls
