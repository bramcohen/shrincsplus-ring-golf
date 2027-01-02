import Uniform2754OrdinaryHistoryProbePickBandsMono
import Uniform2754OrdinaryHistoryProbePickAdjEarlyPoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

structure Well (b : ℕ) (g : H → Status) : Prop where
  ready : Paired.History2754Arrival.domain b g
  marks : Paired.History2754Arrival.unique g
  plain : Assignment.regularSend g

theorem wellRoots (K : Finset H) : Well 0 (Paired.rootGroup K) := by
  refine ⟨?_,rootsUnique K,Assignment.plainRoots K⟩
  intro j
  unfold Paired.rootGroup
  split <;> exact True.intro

theorem wellStep {g : H → Status} (old : Well b g)
    (r : H → Run) (mem : r ∈ Wide.available u b g) :
    Well (b+1) (afterwards b g defer (Choice.plain ∘ r)) := by
  let a : Paired.Labeling ∅ H := default
  have absent (j : H) : Paired.role a j = none := by
    unfold Paired.role
    exact dif_neg fun ⟨x,_⟩ => notMem_empty x.1.val x.1.property
  let f : Fin 4 → Bool := fun _ => false
  have pick (j : H) :
      ∃ i : Fin (Paired.offers (g j) u b f (Paired.role a j)).length,
        (Paired.offers (g j) u b f (Paired.role a j)).get i = Choice.plain (r j) := by
    apply List.mem_iff_get.mp
    rw [absent,Paired.offers]
    exact List.mem_map.mpr ⟨r j,List.mem_toFinset.mp (Fintype.mem_piFinset.mp mem j),rfl⟩
  choose i hi using pick
  have hp : Paired.picked (g:=g) (u:=u) (b:=b) (f:=f) (l:=Paired.role a) i =
      Choice.plain ∘ r := funext hi
  refine ⟨?_,?_,Assignment.keepPlain old.plain b r _⟩
  · rw [← hp]
    exact Paired.History2754Arrival.next old.ready i
  rw [← hp]
  exact retainUnique (a:=a) old.ready old.marks i

#print axioms wellStep
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

abbrev Bound (H : Type) := ℕ → ℕ → (H → Status) → ℚ

def localBound (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band) (Q : Bound H) :=
  (∀ a g, Well 7 g → directRun u k d C j 0 a g ≤ Q 7 a g) ∧
  (∀ b : Fin 11,b.val < 7 → ∀ a g,Well b.val g →
    priced g u k b ∅ (fun r => Q (b.val+1) (max a (Paired.History2754Arrival.count g r))
      (afterwards b.val g defer r)) ≤ Q b.val a g)

theorem prefixBound {d : Fin 4} {C : RowCost H} {j : Band} {Q : Bound H}
    (cert : localBound u k d C j Q)
    (p : ℕ) (length : p ≤ 7) (a : ℕ) (g : H → Status) (valid : Well (7-p) g) :
    directRun u k d C j p a g ≤ Q (7-p) a g := by
  induction p generalizing a g with
  | zero => exact cert.1 a g valid
  | succ p ih =>
    let b : Fin 11 := ⟨7-(p+1),by omega⟩
    have small : b.val < 7 := by dsimp only [b];omega
    rw [directRun]
    refine le_trans ?_ (cert.2 b small a g valid)
    refine pricedMono _ _ _ _ _ _ _ fun r hr _ => ?_
    have step := wellStep (b:=b.val) valid r hr
    rw [show b.val+1 = 7-p by dsimp only [b];omega] at step ⊢
    exact ih (by omega) _ _ step

theorem rootBound {d : Fin 4} {C : RowCost H} {j : Band} {Q : Bound H}
    (direct : j.val < 3) (cert : localBound u k d C j Q) :
    root u k d C j ≤ Paired.normalized u false (fun _ _ _ => Q 0 0) := by
  unfold root Paired.normalized Paired.numerator
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun K _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  change run u k d C j 7 0 false false (Paired.rootGroup K) ≤ Q 0 0 (Paired.rootGroup K)
  rw [directEq direct]
  exact prefixBound cert 7 (by decide) 0 _ (wellRoots K)

#print axioms rootBound
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

theorem darkRank (b : Fin 11) :
    History2754.coeff b (fun _ : H => Choice.plain .dark) ∅ = 0 := by
  have no (z : H → Fin (radix b.val)) (t : Fin (radix b.val)) :
      ¬ matchesMask b.val ∅ (fun _ => Choice.plain .dark) z t := by
    intro m
    obtain ⟨j,hj⟩ := (m 0).mpr (notMem_empty _)
    norm_num [Choice.run,Run.atom,Paths.offerAt,Paths.select] at hj
  rw [← rankOnce]
  simp only [avg,Masks.ind,if_neg (no _ _),sum_const_zero,zero_div]

theorem emptyRoots (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band) (a : ℕ) :
    directRun u k d C j 7 a (Paired.rootGroup ∅) = 0 := by
  rw [directRun]
  unfold priced
  refine sum_eq_zero fun r hr => ?_
  have off : r = fun _ => .dark := by
    funext x
    have mem := List.mem_toFinset.mp (Fintype.mem_piFinset.mp hr x)
    have em : Paired.rootGroup (∅ : Finset H) x = .pending := by simp [Paired.rootGroup]
    rw [em] at mem
    have one : Paired.menu .pending u (7-(6+1)) = [.dark] := rfl
    rw [one] at mem
    exact List.mem_singleton.mp mem
  rw [transition,off]
  simp only [Function.comp_def,darkRank,mul_zero,zero_mul]

#print axioms emptyRoots
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

def rootMix (u n : ℕ) (q : ℕ → ℚ) :=
  (∑ i ∈ range (n+1),(n.choose i:ℚ)*(((u-1:ℕ):ℚ)^(n-i)*q i))/(u:ℚ)^n

theorem rootCompare (u : ℕ) (Q : Finset H → ℚ) (q : ℕ → ℚ)
    (cap : ∀ K,Q K ≤ q K.card) :
    (∑ K : Finset H,(((u-1:ℕ):ℚ)^(Fintype.card H-K.card))*Q K)/(u:ℚ)^Fintype.card H ≤
      rootMix u (Fintype.card H) q := by
  unfold rootMix
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [←powerset_univ]
  have mem : ∀ K ∈ (univ : Finset H).powerset,K.card ∈ range (Fintype.card H+1) :=
    fun K _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ K))
  rw [←sum_fiberwise_of_maps_to mem]
  refine sum_le_sum fun i _ => ?_
  have eq : ((univ : Finset H).powerset.filter fun K => K.card=i) = powersetCard i univ := by
    ext K
    simp only [mem_filter,mem_powerset,mem_powersetCard]
  rw [eq]
  have upper (K : Finset H) (h : K ∈ powersetCard i univ) :=
    mul_le_mul_of_nonneg_left (cap K) (by positivity : 0 ≤ ((u-1:ℕ):ℚ)^(Fintype.card H-K.card))
  apply le_trans (sum_le_sum upper)
  apply le_of_eq
  calc
    _ = ∑ _K ∈ powersetCard i (univ : Finset H), ((u-1:ℕ):ℚ)^(Fintype.card H-i)*q i := by
      refine sum_congr rfl fun K h => ?_
      rw [(mem_powersetCard.mp h).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ]

#print axioms rootCompare
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

def RootClaim (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band) (q : ℕ → ℚ) :=
  ∃ Q,localBound u k d C j Q ∧ 0 ≤ q 0 ∧
     ∀ K : Finset H,K.Nonempty → Q 0 0 (Paired.rootGroup K) ≤ q K.card

theorem binomial {j : Band} (direct : j.val < 3) {d : Fin 4} {C : RowCost H}
    {q : ℕ → ℚ} (cert : RootClaim u k d C j q) :
    root u k d C j ≤ rootMix u (Fintype.card H) q := by
  obtain ⟨Q,bound,nn,init⟩ := cert
  unfold root Paired.normalized Paired.numerator
  change (∑ K : Finset H, (((u-1:ℕ):ℚ)^(Fintype.card H-K.card))*run u k d C j 7 0 false false (Paired.rootGroup K))/(u:ℚ)^Fintype.card H ≤ _
  apply rootCompare
  intro K
  rw [directEq direct]
  by_cases h : K.Nonempty
  · exact (prefixBound bound 7 (by decide) 0 (Paired.rootGroup K) (wellRoots K)).trans (init K h)
  rw [not_nonempty_iff_eq_empty.mp h,emptyRoots,card_empty]
  exact nn

theorem directRateBound {C : Costs} {j : Band} (direct : j.val < 3)
    (q : Fin 3 → ℕ → Fin 4 → ℕ → ℚ)
    (cert : ∀ k n, 3 ≤ n → n ≤ 28 → ∀ d,
      RootClaim (Event.width k) 26 d (C k n d) j (q k n d)) :
    tableCost (bill C 26 j) ≤ tableCost (fun k i =>
      if i.val+1 ≤ 2 then 0 else ∑ d : Fin 4, Load.unitCap k *
        rootMix (Event.width k) (i.val+1) (q k (i.val+1) d)) := by
  apply tableMono
  intro k i
  unfold bill
  split
  · exact le_rfl
  refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (Load.capPos k)
  have p := binomial direct (cert k (i.val+1) (by omega) (by omega) d)
  rw [Fintype.card_fin] at p
  exact p

#print axioms directRateBound
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
