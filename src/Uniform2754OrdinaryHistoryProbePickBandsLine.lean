import Uniform2754OrdinaryHistoryProduct
import Uniform2754OrdinaryHistoryProbePickBandsCohorts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def unitFee (v : Status) (r : Run) : ℚ :=
  if r=.dark then 1 else
  (if v.live then 1 else (1:ℚ)/4096) * (r.atom 1).copies / 16

def inflation (u b : ℕ) (v : Status) (r : Run) : ℚ :=
  if v.live=false ∧ r≠.dark then 4096 * v.rate u b r.first else 1

theorem feeSplit (u b : ℕ) (v : Status) (r : Run) :
    Wide.fee u b v r = inflation u b v r * unitFee v r := by
  simp only [Wide.fee,Paired.cost,Choice.shape,prepaid,if_true,Nat.cast_one,mul_one,
    inflation,unitFee]
  by_cases off : r=.dark
  · simp [off]
  cases v <;> simp only [Status.live,Bool.true_eq_false,Bool.false_eq_true,if_false,if_true,ne_eq,off,
    not_false_eq_true,and_true,Status.rate] <;> ring

def ticket (u b : ℕ) (g : H → Status) (r : H → Run) :=
  ∏ j ∈ entered g r,4096 * (g j).rate u b (r j).first

def tariff (g : H → Status) (r : H → Run) (n : ℚ) :=
  ∏ j,unitFee (g j) (r j) * (if (r j).wide then n else 1)

theorem splitPayment (u b : ℕ) (g : H → Status) (r : H → Run) (n : ℚ) :
    paidSend g u b r n = ticket u b g r * tariff g r n := by
  unfold paidSend ticket entered tariff
  rw [prod_filter,←prod_mul_distrib]
  exact prod_congr rfl fun j _ => by rw [feeSplit,mul_assoc];rfl

def unitTransition (g : H → Status) (b : Fin 11) (m : Mask) (r : H → Run) :=
  ((tariff g r 0 + tariff g r 2)/2) * History2754.coeff b (Choice.plain ∘ r) m

theorem splitTransition (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (r : H → Run) :
    transition g u b m r = ticket u b.val g r * unitTransition g b m r := by
  rw [transition,unitTransition,splitPayment,splitPayment]
  ring

end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def high (b : ℕ) : Status → ℕ
  | .released w _ _ _ => if b-w=2 then 2 else 0
  | _ => 0

theorem top (h : Well b g) (j : H) (i u : ℕ) :
    (g j).rate u b i ≤ (g j).rate u b (high b (g j)) := by
  have valid := h.ready j
  cases e : g j with
  | centered | pending => exact le_rfl
  | released a t r m =>
    rw [e] at valid
    have rad : 0 < r := by rcases valid.2.2.1 with p|p|p <;> omega
    have hi : 1 ≤ premium r m := by unfold premium;split <;> omega
    simp only [Status.rate,high]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Nat.cast_le.mpr
    unfold enter
    split_ifs <;> omega

def charge (g : H → Status) (u b : ℕ) (S : Finset H) :=
  ∏ j ∈ S,4096 * (g j).rate u b (high b (g j))

theorem topTicket (h : Well b g) (u : ℕ) (r : H → Run) :
    ticket u b g r ≤ charge g u b (entered g r) := by
  exact prod_le_prod (fun _ _ => mul_nonneg (by norm_num) (Status.ratePos ..))
    (fun j _ => mul_le_mul_of_nonneg_left (top h j _ _) (by norm_num))

theorem unitNonneg (g : H → Status) (b : Fin 11) (m : Mask) (r : H → Run) :
    0 ≤ unitTransition g b m r := by
  have pos (n : ℚ) (hn : 0 ≤ n) : 0 ≤ tariff g r n := by
    refine prod_nonneg fun i _ => mul_nonneg ?_ ?_
    · unfold unitFee
      split_ifs <;> positivity
    split <;> first | exact hn | norm_num
  rw [unitTransition,←rankOnce]
  exact mul_nonneg (div_nonneg (add_nonneg (pos 0 le_rfl) (pos 2 (by norm_num))) (by norm_num))
    (div_nonneg (sum_nonneg fun _ _ => nonnegAvg _) (by positivity))

end Cohorts
end Seam.PhysicalSum.Bands
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def allowed (g : H → Status) (b : ℕ) (r : H → Run) :=
  ∀ j ∈ entered g r, j ∉ layer b 1 g ∧ (j ∈ layer b 2 g → 2 ≤ (r j).first)

theorem validRow (b : Fin 11) (h : Well b.val g) (m : Mask)
    (ok : transition g u b m r ≠ 0) : allowed g b.val r := by
  intro j hj
  constructor
  · intro one
    unfold layer at one
    split at one
    · have p := lastRetained h b rfl m ok (b.val-1) (by omega)
      rw [retained _ (by omega)] at p
      have z : j ∈ released (b.val-1) g \ entered g r := by rw [p];exact one
      exact (mem_sdiff.mp z).2 hj
    exact notMem_empty _ one
  intro two
  unfold layer at two
  split at two
  · exact restricted h b rfl m ok (b.val-2) (by omega) j two hj
  exact (notMem_empty _ two).elim

def whenPaid (g : H → Status) (_u : ℕ) (b : Fin 11) (m : Mask) (r : H → Run) :=
  if allowed g b.val r then unitTransition g b m r else 0

theorem upper (b : Fin 11) (h : Well b.val g) (m : Mask) (u : ℕ) (r : H → Run) :
    transition g u b m r ≤ charge g u b.val (entered g r) * whenPaid g u b m r := by
  unfold whenPaid
  split
  · rw [splitTransition]
    exact mul_le_mul_of_nonneg_right (topTicket h u r) (unitNonneg ..)
  rename_i off
  rw [mul_zero]
  exact le_of_eq (Classical.byContradiction fun p => off (validRow b h m p))

def slice (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (S : Finset H)
    (V : ℕ → ℚ) :=
  ∑ r ∈ (Wide.available u b.val g).filter (fun r => entered g r = S),
    whenPaid g u b m r * V (live (moved b.val g r)).card

theorem splitRoll (b : Fin 11) (h : Well b.val g) (m : Mask) (u k : ℕ)
    (V : ℕ → ℕ → ℕ → ℚ) (pos : ∀ j n t,0 ≤ V j n t) :
    roll g u k b m V ≤
      ∑ S : Finset H,charge g u b.val S * (if S.card < k then
        slice g u b m S (fun j => V j S.card (S ∩ layer b.val 2 g).card) else 0) := by
  have mem : ∀ r ∈ Wide.available u b.val g, entered g r ∈ (univ : Finset (Finset H)) :=
    fun _ _ => mem_univ _
  unfold roll
  rw [←sum_fiberwise_of_maps_to mem]
  refine sum_le_sum fun S _ => ?_
  by_cases small : S.card < k
  · rw [if_pos small,slice,mul_sum]
    refine sum_le_sum fun r hr => ?_
    have e : entered g r=S := (mem_filter.mp hr).2
    have a : activations g r=S.card := congrArg Finset.card e
    rw [a,if_pos small,late,e,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by rw [←e];exact upper b h m u r) (pos ..)
  rw [if_neg small,mul_zero]
  refine le_of_eq (sum_eq_zero fun r hr => ?_)
  have a : activations g r=S.card := congrArg Finset.card (show entered g r=S from (mem_filter.mp hr).2)
  rw [a,if_neg small,mul_zero]

end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def scan (n : ℕ) (p : ℕ → ℚ) (f : ℕ → ℚ) :=
  ∑ i ∈ range (n+1), p i * f i

def major (g : H → Status) (u b : ℕ) (S : Finset H) (p : ℕ → ℚ) :=
  ∀ d, (∑ x ∈ powersetCard d S,charge g u b x) ≤ p d

theorem scanBound {S : Finset H} {p f : ℕ → ℚ} (h : major g u b S p)
    (pos : ∀ n,0 ≤ f n) :
    (∑ x ∈ S.powerset,charge g u b x * f x.card) ≤ scan S.card p f := by
  have mem : ∀ x ∈ S.powerset,x.card ∈ range (S.card+1) :=
    fun x hx => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hx)))
  unfold scan
  rw [←sum_fiberwise_of_maps_to mem]
  refine sum_le_sum fun i _ => ?_
  have e : S.powerset.filter (fun x => x.card=i)=powersetCard i S := by
    ext x
    rw [mem_filter,mem_powersetCard,mem_powerset]
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i) (pos i))
  rw [sum_mul]
  exact sum_le_sum fun x hx => le_of_eq (by rw [(mem_powersetCard.mp hx).2])

theorem majorLive (hu : Width u) (h : Well b g) (a : ℕ) :
    major g u b (layer b a g) (Assignment.agePrice (layer b a g).card) := by
  intro d
  refine Assignment.cohort (b:=b) hu h.plain h.marks _ (b-a) ?_ (fun j => high b (g j)) d
  intro j hj
  unfold layer at hj
  split at hj
  · exact (mem_filter.mp hj).2
  exact (notMem_empty _ hj).elim

def old (g : H → Status) (b : ℕ) :=
  univ \ (live g ∪ layer b 1 g ∪ layer b 2 g ∪ layer b 3 g)

def unit (n : ℕ) (rate : ℚ) (d : ℕ) := (n.choose d:ℚ) * rate^d

theorem oldMajor (h : Well b g) {rate : ℚ} (on : 1 ≤ rate)
    (pend : 4096 * startRate u b ≤ rate) :
    major g u b (old g b) (unit (old g b).card rate) := by
  have bound (j : H) (hj : j ∈ old g b) :
      4096 * (g j).rate u b (high b (g j)) ≤ rate := by
    have valid := h.ready j
    have off := (mem_sdiff.mp hj).2
    cases e : g j with
    | pending => exact pend
    | centered =>
      exact (off (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨mem_univ _,by rw [e];rfl⟩))))).elim
    | released w t v k =>
      rw [e] at valid
      have lt : w < b := valid.1
      have mem (a : ℕ) (ha : w+a=b) : j ∈ layer b a g := by
        rw [layer,if_pos (by omega),show b-a=w by omega]
        exact mem_filter.mpr ⟨mem_univ _,t,v,k,e⟩
      have age : 4 ≤ b-w := by
        have o : w+1≠b := fun z => off (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem 1 z))))
        have p : w+2≠b := fun z => off (mem_union_left _ (mem_union_right _ (mem 2 z)))
        have q : w+3≠b := fun z => off (mem_union_right _ (mem 3 z))
        omega
      rw [Assignment.unitOld age]
      exact le_trans (by norm_num) on
  intro d
  calc
    _ ≤ ∑ _x ∈ powersetCard d (old g b),rate^d := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨sub,card⟩ := mem_powersetCard.mp hx
      have m := prod_le_prod (s:=x) (fun j _ => mul_nonneg (by norm_num : (0:ℚ) ≤ 4096)
        ((g j).ratePos u b (high b (g j)))) (fun j hj => bound j (sub hj))
      rw [prod_const,card] at m
      exact m
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard,unit]

end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def eligible (b : ℕ) (g : H → Status) := layer b 2 g ∪ (layer b 3 g ∪ old g b)

theorem member (ok : allowed g b r) : entered g r ⊆ eligible b g := by
  intro j hj
  by_cases two : j ∈ layer b 2 g
  · exact mem_union_left _ two
  by_cases three : j ∈ layer b 3 g
  · exact mem_union_right _ (mem_union_left _ three)
  have dark : j ∉ live g := by
    intro on
    have eq := (mem_filter.mp on).2
    rw [(mem_filter.mp hj).2.1] at eq
    contradiction
  have one := (ok j hj).1
  exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,
    by simp only [mem_union,dark,one,two,three,or_self,not_false_eq_true]⟩))

theorem skip (u : ℕ) (b : Fin 11) (m : Mask) (S : Finset H) (V : ℕ → ℚ)
    (missing : ¬ S ⊆ eligible b.val g) : slice g u b m S V = 0 := by
  refine sum_eq_zero fun r hr => ?_
  have off : ¬ allowed g b.val r := by
    intro z
    exact missing (by rw [←(mem_filter.mp hr).2];exact member z)
  rw [whenPaid,if_neg off,zero_mul]

def priceSet (g : H → Status) (u b : ℕ) (f : ℕ → ℕ → ℚ) :=
  ∑ S ∈ (eligible b g).powerset,charge g u b S * f S.card (S ∩ layer b 2 g).card

theorem bySet (b : Fin 11) (h : Well b.val g) (m : Mask) (u k : ℕ)
    (V : ℕ → ℕ → ℕ → ℚ) (pos : ∀ j n t,0 ≤ V j n t)
    (f : ℕ → ℕ → ℚ) (bound : ∀ S ⊆ eligible b.val g,S.card < k →
      slice g u b m S (fun j => V j S.card (S ∩ layer b.val 2 g).card) ≤
      f S.card (S ∩ layer b.val 2 g).card) :
    roll g u k b m V ≤ priceSet g u b.val (fun n t => if n < k then f n t else 0) := by
  refine (splitRoll b h m u k V pos).trans ?_
  unfold priceSet
  rw [←sum_subset (subset_univ (eligible b.val g).powerset) (f:=fun S =>
    charge g u b.val S * (if S.card < k then
      slice g u b m S (fun j => V j S.card (S ∩ layer b.val 2 g).card) else 0)) ?_]
  · refine sum_le_sum fun S hs => mul_le_mul_of_nonneg_left ?_ ?_
    · dsimp only
      split
      · exact bound S (mem_powerset.mp hs) ‹_›
      exact le_rfl
    exact prod_nonneg fun _ _ => mul_nonneg (by norm_num) (Status.ratePos ..)
  intro S _ out
  rw [skip _ _ _ _ _ (fun z => out (mem_powerset.mpr z)),ite_self,mul_zero]

end Cohorts
end Seam.PhysicalSum.Bands
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


theorem disj (b : ℕ) (g : H → Status) :
    Disjoint (layer b 2 g) (layer b 3 g ∪ old g b) ∧
      Disjoint (layer b 3 g) (old g b) := by
  have d : Disjoint (layer b 2 g) (layer b 3 g) := by
    refine disjoint_left.mpr fun j h2 h3 => ?_
    unfold layer at h2 h3
    split_ifs at h2 h3
    all_goals try exact notMem_empty _ h2
    all_goals try exact notMem_empty _ h3
    obtain ⟨a,k,m,e⟩ := (mem_filter.mp h2).2
    obtain ⟨i,u,v,p⟩ := (mem_filter.mp h3).2
    have := (Status.released.inj (e.symm.trans p)).1
    omega
  exact ⟨disjoint_union_right.mpr ⟨d,disjoint_left.mpr (fun _ h s =>
      (mem_sdiff.mp s).2 (mem_union_left _ (mem_union_right _ h)))⟩,
    disjoint_left.mpr (fun _ h s => (mem_sdiff.mp s).2 (mem_union_right _ h))⟩

theorem expand (g : H → Status) (u b : ℕ) (f : ℕ → ℕ → ℚ) :
    priceSet g u b f =
      ∑ x ∈ (layer b 2 g).powerset,charge g u b x *
        ∑ y ∈ (layer b 3 g).powerset,charge g u b y *
          ∑ z ∈ (old g b).powerset,charge g u b z *
            f (x.card+y.card+z.card) x.card := by
  unfold priceSet eligible
  rw [Assignment.subPairs (disj b g).1]
  refine sum_congr rfl fun x hx => ?_
  rw [Assignment.subPairs (disj b g).2,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have dx := mem_powerset.mp hx
  have dy := mem_powerset.mp hy
  have dz := mem_powerset.mp hz
  have yz := (disj b g).2.mono dy dz
  have xyz := (disj b g).1.mono dx (union_subset_union dy dz)
  have eq : (x ∪ (y ∪ z)) ∩ layer b 2 g = x := by
    ext i
    constructor
    · intro h
      obtain ⟨v,l⟩ := mem_inter.mp h
      exact (mem_union.mp v).resolve_right (fun t =>
        disjoint_left.mp (disj b g).1 l (union_subset_union dy dz t))
    exact fun h => mem_inter.mpr ⟨mem_union_left _ h,dx h⟩
  rw [eq,card_union_of_disjoint xyz,card_union_of_disjoint yz,←Nat.add_assoc]
  unfold charge
  rw [prod_union xyz,prod_union yz]
  ring

theorem scanNN {n : ℕ} {p f : ℕ → ℚ} (a : ∀ i,0 ≤ p i) (h : ∀ i,0 ≤ f i) :
    0 ≤ scan n p f := sum_nonneg fun i _ => mul_nonneg (a i) (h i)

theorem topScan {S : Finset H} {p f : ℕ → ℚ} (h : major g u b S p)
    (pos : ∀ n,0 ≤ f n) (V : Finset H → ℚ)
    (up : ∀ x ∈ S.powerset,V x ≤ f x.card) :
    (∑ x ∈ S.powerset,charge g u b x * V x) ≤ scan S.card p f := by
  refine le_trans ?_ (scanBound h pos)
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (up x hx) ?_
  exact prod_nonneg fun _ _ => mul_nonneg (by norm_num) (Status.ratePos ..)

end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def estimate (a c n : ℕ) (rate : ℚ) (f : ℕ → ℕ → ℚ) :=
  scan a (Assignment.agePrice a) fun i =>
    scan c (Assignment.agePrice c) fun j =>
      scan n (unit n rate) fun l => f (i+j+l) i

theorem estimateBound (hu : Width u) (h : Well b g) {rate : ℚ} (on : 1 ≤ rate)
    (pend : 4096 * startRate u b ≤ rate) (f : ℕ → ℕ → ℚ) (pos : ∀ i j,0 ≤ f i j) :
    priceSet g u b f ≤
      estimate (layer b 2 g).card (layer b 3 g).card (old g b).card rate f := by
  have ordinary (i : ℕ) : 0 ≤ unit (old g b).card rate i := by
    have : 0 ≤ rate := le_trans (by norm_num) on
    unfold unit
    positivity
  have extra (i : ℕ) : 0 ≤ Assignment.agePrice (layer b 3 g).card i := by
    unfold Assignment.agePrice
    positivity
  rw [expand,estimate]
  refine topScan (majorLive hu h 2) (fun i =>
    scanNN extra fun j => scanNN ordinary fun l => pos _ _) _ ?_
  intro x _
  refine topScan (majorLive hu h 3) (fun j => scanNN ordinary fun l => pos _ _) _ ?_
  intro y _
  exact scanBound (oldMajor h on pend) (fun _ => pos _ _)

theorem compressed (hu : Width u) (b : Fin 11) (h : Well b.val g) (m : Mask) (k : ℕ)
    (V : ℕ → ℕ → ℕ → ℚ) (pos : ∀ j n t,0 ≤ V j n t)
    (f : ℕ → ℕ → ℚ) (nn : ∀ n t, 0 ≤ f n t)
    (bound : ∀ S ⊆ eligible b.val g,S.card < k →
      slice g u b m S (fun j => V j S.card (S ∩ layer b.val 2 g).card) ≤
      f S.card (S ∩ layer b.val 2 g).card) :
    roll g u k b m V ≤ estimate (layer b.val 2 g).card (layer b.val 3 g).card
      (old g b.val).card (max 1 (4096*startRate u b.val)) (fun n t => if n<k then f n t else 0) := by
  refine (bySet b h m u k V pos f bound).trans
    (estimateBound hu h (le_max_left ..) (le_max_right ..) _ ?_)
  intro n t
  split
  · exact nn n t
  exact le_rfl

end Cohorts
end Seam.PhysicalSum.Bands
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def gate (v : Status) (chosen late : Prop) (r : Run) :=
  (v.live=false ∧ r≠.dark ↔ chosen) ∧ (chosen → late → 2 ≤ r.first)

theorem gateEq {S : Finset H} (sub : S ⊆ eligible b g) (r : H → Run) :
    (∀ j,gate (g j) (j∈S) (j∈layer b 2 g) (r j)) ↔
      entered g r=S ∧ allowed g b r := by
  have no (j : H) (hj : j ∈ S) : j ∉ layer b 1 g := by
    intro a
    have z := sub hj
    have single {t : ℕ} (big : 1 < t) (e : j ∈ layer b t g) : False := by
      unfold layer at e a
      split_ifs at e a
      all_goals try exact notMem_empty _ e
      all_goals try exact notMem_empty _ a
      obtain ⟨i,k,m,p⟩ := (mem_filter.mp e).2
      obtain ⟨s,l,d,q⟩ := (mem_filter.mp a).2
      have := (Status.released.inj (p.symm.trans q)).1
      omega
    rcases mem_union.mp z with two|v
    · exact single (by decide) two
    rcases mem_union.mp v with three|old
    · exact single (by decide) three
    exact (mem_sdiff.mp old).2 (mem_union_left _ (mem_union_left _ (mem_union_right _ a)))
  have entry (j : H) : j ∈ entered g r ↔ (g j).live=false ∧ r j ≠ .dark := by
    simp [entered]
  constructor
  · intro ok
    have eq : entered g r=S := by ext j;exact (entry j).trans (ok j).1
    refine ⟨eq,fun j hj => ?_⟩
    rw [eq] at hj
    exact ⟨no j hj,(ok j).2 hj⟩
  rintro ⟨eq,ok⟩ j
  subst S
  exact ⟨(entry j).symm,fun z => (ok j z).2⟩

def still (v : Status) (r : Run) := if r=.dark then v.live else (r.atSlot 3).live

theorem remain (b : ℕ) (g : H → Status) (r : H → Run) :
    live (moved b g r) = univ.filter (fun j => still (g j) (r j)=true) := by
  ext j
  simp only [live,mem_filter,mem_univ,true_and]
  have same (v : Status) (x : Run) (mark : Bool) :
      (v.after b (.plain x) mark).live = still v x := by
    unfold Status.after
    split_ifs with h l
    · exact (if_pos h : still v x = v.live).symm
    · unfold still
      rw [if_neg (show x ≠ .dark from h)]
      exact l.symm
    unfold still
    rw [if_neg (show x ≠ .dark from h)]
    exact (Bool.eq_false_iff.mpr l).symm
  exact iff_of_eq (congrArg (· = true) (same _ _ _))

end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


open PhysicalRanks

def line (v : Status) (u b : ℕ) (W : Run → ℚ) :=
  ∑ r ∈ (Paired.menu v u b).toFinset,
    C8 (W r) * tagD8^(if still v r then 1 else 0 : ℕ)

def evaluateLine (F : ℕ → ℚ) := History2754.finish (fun _ i _ => F i)

theorem oneEvaluate (F : ℕ → ℚ) (x : ℚ) (i : ℕ) :
    evaluateLine F (C8 x * tagD8^i) = x * F i := by
  simpa only [evaluateLine,pow_zero,mul_one,one_mul,mul_comm] using
    History2754.evaluate (fun _ j _ => F j) x 0 i 0

theorem evaluateProduct (g : H → Status) (u b : ℕ) (W : H → Run → ℚ) (F : ℕ → ℚ) :
    (∑ r ∈ Wide.available u b g,(∏ j,W j (r j))*F (live (moved b g r)).card) =
      evaluateLine F (∏ j,line (g j) u b (W j)) := by
  unfold line Wide.available
  rw [prod_univ_sum,map_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [prod_mul_distrib,←map_prod,prod_pow_eq_pow_sum,←sum_filter,sum_const,
    smul_eq_mul,mul_one,oneEvaluate,remain]

end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
