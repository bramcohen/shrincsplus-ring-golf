import Uniform2752JoinReady
import Uniform2752TreeSites

/-! Lift the per-site recovery test to a full root list. -/
namespace Uniform2752.JoinSupply
open Uniform2752.Trees Uniform2752.JoinReplay Uniform2752.JoinClean
open Uniform2752.JoinProducer Uniform2752.JoinPackets Uniform2752.JoinReady
open Uniform2752.JoinHeap Uniform2752.JoinTails
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def locate (j : ℕ) : Shape → ℕ → ℕ → ℕ × Shape
  | t, 0, _ => (j,t)
  | .leaf n, _+1, _ => (j,.leaf n)
  | .join _ _ _ a b, d+1, k =>
    if k < 2^d then locate (2*j) a d k else locate (2*j+1) b d (k-2^d)

theorem charged (j : ℕ) (t : Shape) (d k u m n c : ℕ) (a b : Shape)
    (e : locate j t d k = (u,.join m n c a b)) (hm : m ≠ 1) :
    t.chargedAt d k = some (m,n,c) := by
  induction d generalizing j t k with
  | zero =>
    rw [locate] at e
    cases e
    simp [Shape.chargedAt,hm]
  | succ d ih =>
    cases t with
    | leaf => simp [locate] at e
    | join =>
      rw [locate] at e
      rw [Shape.chargedAt]
      split at e
      · rw [if_pos (by assumption)]; exact ih _ _ _ e
      · rw [if_neg (by assumption)]; exact ih _ _ _ e

def layoutOk (t : Fin 4) (j : ℕ) : Shape → Bool
  | .leaf _ => true
  | .join m n c a b =>
    decide (a.out = n ∧ b.out = n ∧
      (if m = 1 then c ≤ n*n else (1 ≤ j ∧ j < leaves t) ∧ 2*j+1 < leaves t)) &&
    layoutOk t (2*j) a && layoutOk t (2*j+1) b

theorem layouts : ∀ i : Fin 3, layoutOk i.castSucc 1 (ht i) = true := by decide +kernel

private theorem all_rows (L R : List ℕ) :
    (JoinReuse.rows (fun _ => true) L R).length = L.length * R.length := by
  unfold JoinReuse.rows
  induction L with
  | nil => simp
  | cons a l ih => simp [Nat.succ_mul, Nat.add_comm]

theorem full (L R : List Value) :
    (JoinPairs.payloads L R (agree 1) pack true).length = L.length * R.length := by
  have e : JoinPairs.atPair L R (agree 1) = fun _ => true := by
    funext x
    simp [JoinPairs.atPair, agree, Nat.mod_one]
  simp only [JoinPairs.payloads, JoinPairs.order, if_true, List.length_map, e, all_rows,
    List.length_range]

variable (T : Tree) (f : Tree.Prepare) (g : G)

/-- Each charged join reaches its cap whenever its two recovery inputs
are complete and have distinct values. -/
def Ready (j : ℕ) (s : Shape) : Prop :=
  ∀ d k u m n c a b, k < 2^d → locate j s d k = (u,.join m n c a b) →
    m ≠ 1 → ∀ h : 1 ≤ u ∧ u < leaves T.layer, 2*u+1 < leaves T.layer →
    Unique T f g (2*u) a → Unique T f g (2*u+1) b →
    ((scan T f).run g (2*u) a).batch.length = n →
    ((scan T f).run g (2*u+1) b).batch.length = n →
    c ≤ (incoming T f ⟨u,h⟩ a b g m).length

theorem enough (j : ℕ) (s : Shape) (ok : layoutOk T.layer j s = true)
    (clean : NoTwins T f g j s) (ready : Ready T f g j s) :
    ((scan T f).run g j s).batch.length = s.out := by
  induction s generalizing j with
  | leaf => simp [Rules.run,Shape.out]
  | join m n c a b left right =>
    simp only [layoutOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨ea,eb,cond⟩,va⟩,vb⟩ := ok
    rw [NoTwins] at clean
    obtain ⟨⟨_,ul⟩,⟨_,ur⟩,cl,cr⟩ := clean
    have l := (left _ va cl (by
      intro d k u w z v x y hk e
      apply ready (d+1) k u w z v x y
      · rw [pow_succ]; omega
      · rw [locate,if_pos hk]; exact e)).trans ea
    have r := (right _ vb cr (by
      intro d k u w z v x y hk e
      apply ready (d+1) (2^d + k) u w z v x y
      · rw [pow_succ]; omega
      · rw [locate,if_neg (by omega), Nat.add_sub_cancel_left]; exact e)).trans eb
    simp only [Rules.run, Runs.keep, show (scan T f).combine = combine from rfl, combine, Runs.map, List.length_take, Shape.out]
    apply Nat.min_eq_left
    split at cond
    · subst m
      rw [full,List.length_map,List.length_map,l,r]
      exact cond
    · exact ready 0 0 j m n c a b (by decide) rfl (by assumption) cond.1 cond.2 ul ur l r

#print axioms layouts
#print axioms enough
end
end Uniform2752.JoinSupply
