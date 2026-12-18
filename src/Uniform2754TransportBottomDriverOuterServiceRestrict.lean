import Uniform2754TransportBottomDriverOuterServiceFixed
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
variable {sz : Sizes} {D K A : Type} {n : ℕ}
variable {P B : Type} [DecidableEq B] [Fintype P] [DecidableEq P] [Fintype B] [Nonempty B]
    (S : Finset B) (ok : P → Finset B)
def withinS (f : (P → B) → ℚ) (r : P → B) :=
  if ∀ p, r p ∈ S then f r else 0
def band (k : P → Prop) := (fiber (vector ok) k).filter (fun r => ∀ p, r p ∈ S)
theorem within_update (p : P) (r : P → B) (f : (P → B) → ℚ) :
    (∑ t ∈ ok p, withinS S f (Function.update r p t)) =
      if ∀ q, q ≠ p → r q ∈ S then ∑ t ∈ (ok p).filter (· ∈ S), f (Function.update r p t) else 0 := by
  have equiv (t : B) : (∀ q, Function.update r p t q ∈ S) ↔
      (∀ q, q ≠ p → r q ∈ S) ∧ t ∈ S := by
    constructor
    · intro h
      exact ⟨fun q ne => by simpa only [Function.update_of_ne ne] using h q,
        by simpa only [Function.update_self] using h p⟩
    rintro ⟨h,a⟩ q
    by_cases e : q=p
    · subst q; simpa only [Function.update_self] using a
    simpa only [Function.update_of_ne e] using h q e
  rw [sum_filter]
  by_cases h : ∀ q, q ≠ p → r q ∈ S
  · have ht : (∀ q, q ≠ p → r q ∈ S) = True := propext (iff_of_true h trivial)
    simp only [withinS,equiv,ht,true_and,if_true]
  simp only [withinS,equiv,h,false_and,if_false,sum_const_zero]

theorem restricted (k : P → Prop) (cost bill : P → (P → B) → ℚ)
    (idle : ∀ p r, r p ∉ ok p → cost p r ≤ bill p r)
    (active : ∀ p r, (∑ t ∈ (ok p).filter (· ∈ S), cost p (Function.update r p t)) ≤
      ∑ t ∈ (ok p).filter (· ∈ S), bill p (Function.update r p t))
    (event total : (P → B) → ℚ)
    (cover : ∀ r, vector ok r = k → event r ≤ ∑ p, cost p r)
    (bound : ∀ r, vector ok r = k → (∑ p, bill p r) ≤ total r) :
    (∑ r ∈ band S ok k, event r) / (band S ok k).card ≤
      (∑ r ∈ band S ok k, total r) / (band S ok k).card := by
  have eq (f : (P → B) → ℚ) : (counting (P → B)).ev (only ok k (withinS S f)) =
      (∑ r ∈ band S ok k, f r) / Fintype.card (P → B) := by
    rw [counting_ev]
    simp only [band,fiber,sum_filter]
    congr 1
    apply sum_congr rfl
    intro r _
    by_cases h : vector ok r = k <;> simp [only,h,withinS]
  have h : (counting (P → B)).ev (only ok k (withinS S event)) ≤
      (counting (P → B)).ev (only ok k (withinS S total)) := by
    refine aggregate ok k (fun p => withinS S (cost p)) (fun p => withinS S (bill p)) ?_ ?_ _ _ ?_ ?_
    · intro p r j
      unfold withinS
      split; exact idle p r j; exact le_rfl
    · intro p r
      rw [within_update,within_update]
      split; exact active p r; exact le_rfl
    · intro r j
      by_cases a : ∀ p, r p ∈ S
      · simpa [withinS,a] using cover r j
      simp [withinS,a]
    · intro r j
      by_cases a : ∀ p, r p ∈ S
      · simpa [withinS,a] using bound r j
      simp [withinS,a]
  rw [eq,eq] at h
  exact div_le_div_of_nonneg_right
    ((div_le_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos)).mp h) (Nat.cast_nonneg _)
#print axioms restricted
end Services
namespace Adaptive
variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} (ok : P → Finset Table)
    (z : P → (P → Table) → Config) (blank : Table) (d : Tape n)

theorem exterior (R : Table) (k : P → Prop) (aligned : ∀ p r, (z p r).good = ok p)
    (agree : ∀ r, vector ok r = k → ∃ trace, SameTrace ok z blank d r trace)
    (distinct : ∀ r, Function.Injective fun p => (frozen z blank p r).pos) :
    let W := Services.band (surroundings R) ok k
    (∑ r ∈ W, loss ok z blank d r) / W.card ≤ (∑ r ∈ W, ∑ i, price ok z blank d r i) / W.card := by
  refine Services.restricted (surroundings R) ok k (amount ok z blank d) (rent ok z blank d) ?_ ?_ _ _ ?_ ?_
  · intro p r h
    simp only [amount,rent,if_neg h,le_refl]
  · intro p r
    have h := (frozen z blank p r).fixed_adapt d R
    have good : (frozen z blank p r).good = ok p := aligned p _
    have inter : (frozen z blank p r).fixedGood R = (ok p).filter (· ∈ surroundings R) := by
      rw [←good]
      ext T
      simp only [Config.fixedGood,Bottom.Active.positive,Config.good,successes,mem_filter,mem_univ,true_and,and_comm]
    rw [inter] at h
    refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
    · apply sum_congr rfl
      intro T ht
      simp only [mem_filter] at ht
      replace ht := ht.1
      simp only [amount,frozen,Function.update_self,Function.update_idem,if_pos ht]
    · apply sum_congr rfl
      intro T ht
      simp only [mem_filter] at ht
      replace ht := ht.1
      simp only [rent,frozen,Function.update_self,Function.update_idem,if_pos ht]
  · intro r _
    have nn (p : P) : 0 ≤ amount ok z blank d p r := by
      unfold amount
      split
      · rename_i hp
        have good : (frozen z blank p r).good = ok p := aligned p _
        rw [←good] at hp
        simp only [Config.good,successes,mem_filter,mem_univ,true_and] at hp
        obtain ⟨out,h⟩ := hp
        rw [Config.guess_eq _ _ _ out h]
        exact Action.positive _ _ _ _ _
      exact le_rfl
    unfold loss
    split
    · rename_i h
      obtain ⟨p,hp,fail⟩ := h
      refine le_trans ?_ (single_le_sum (f:=fun p => amount ok z blank d p r) (fun p _ => nn p) (mem_univ p))
      rw [amount,if_pos hp]
      exact fail
    exact sum_nonneg (fun p _ => nn p)
  
  intro r hk
  obtain ⟨trace,ht⟩ := agree r hk
  exact togetherAt ok z blank d r trace ht (distinct r)
#print axioms exterior
end Adaptive
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
