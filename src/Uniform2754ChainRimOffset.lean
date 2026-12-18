import Uniform2754ChainRimAges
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

namespace Cohorts.Offset
variable {g : H → Status} {r : H → Run}


def used (w : ℕ) (g : H → Status) (r : H → Run) := (entered g r ∩ layer w 3 g).card
def spent (w : ℕ) (g : H → Status) (r : H → Run) := (entered g r ∩ marks w 3 g).card
abbrev Trace := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ

def taggedRoll (g : H → Status) (u k : ℕ) (b : Fin 11) (m : Mask) (V : Trace) :=
  ∑ r ∈ Wide.available u b.val g,transition g u b m r *
    (if activations g r < k then
      V (live (moved b.val g r)).card (activations g r) (late b.val g r)
        (hits b.val g r) (used b.val g r) (spent b.val g r) (sent r)
    else 0)

def byCount (g : H → Status) (u b : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) :=
  ∑ S ∈ (eligible b g).powerset,charge g u b S *
    f S.card (S ∩ layer b 2 g).card (S ∩ marks b 2 g).card (S ∩ layer b 3 g).card (S ∩ marks b 3 g).card

def mixedPrice (u k : ℕ) (b : Fin 11) (m : Mask) (live : ℕ)
    (V : Trace) (n t c i p : ℕ) :=
  if n<k then max 0 (pairedMixed u b m live n t (fun j z => V j n t c i p z)) else 0

theorem byMarks (b : Fin 11) (h : Well b.val g) (m : Mask) (u k : ℕ)
    (V : Trace) (pos : ∀ j n t c i p z,0 ≤ V j n t c i p z) :
    taggedRoll g u k b m V ≤ byCount g u b.val (mixedPrice u k b m (live g).card V) := by
  have mem : ∀ r ∈ Wide.available u b.val g, entered g r ∈ (univ : Finset (Finset H)) :=
    fun _ _ => mem_univ _
  unfold taggedRoll byCount
  rw [←sum_fiberwise_of_maps_to mem]
  conv_rhs =>
    rw [show (eligible b.val g).powerset = univ.filter (fun S => S ⊆ eligible b.val g) by ext; simp,sum_filter]
  refine sum_le_sum fun S _ => ?_
  by_cases sub : S ⊆ eligible b.val g
  · rw [if_pos sub,mixedPrice]
    by_cases small : S.card < k
    · rw [if_pos small]
      have nn : 0 ≤ charge g u b.val S :=
        prod_nonneg fun _ _ => mul_nonneg (by norm_num) (Status.ratePos ..)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) nn)
      rw [←markSliceEq u b m S sub,markSlice,mul_sum]
      refine sum_le_sum fun r hr => ?_
      have e : entered g r=S := (mem_filter.mp hr).2
      have a : activations g r=S.card := congrArg Finset.card e
      rw [a,if_pos small,late,hits,used,spent,e,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [←e];exact upper b h m u r) (pos ..)
    rw [if_neg small,mul_zero]
    refine le_of_eq (sum_eq_zero fun r hr => ?_)
    have a : activations g r=S.card := congrArg Finset.card (show entered g r=S from (mem_filter.mp hr).2)
    rw [a,if_neg small,mul_zero]
  rw [if_neg sub]
  refine le_of_eq (sum_eq_zero fun r hr => ?_)
  have off : transition g u b m r=0 := by
    by_contra ok
    exact sub (by rw [←(mem_filter.mp hr).2];exact member (validRow b h m ok))
  rw [off,zero_mul]



theorem markExpand (g : H → Status) (u b : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) :
    byCount g u b f =
      ∑ x ∈ (layer b 2 g).powerset,charge g u b x *
        ∑ y ∈ (layer b 3 g).powerset,charge g u b y *
          ∑ z ∈ (old g b).powerset,charge g u b z *
            f (x.card+y.card+z.card) x.card (x ∩ marks b 2 g).card y.card (y ∩ marks b 3 g).card := by
  unfold byCount eligible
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
  have mark : (x ∪ (y ∪ z)) ∩ marks b 2 g = x ∩ marks b 2 g := by
    calc
      _ = ((x ∪ (y ∪ z)) ∩ layer b 2 g) ∩ marks b 2 g := by
        rw [inter_assoc,inter_eq_right.mpr (within b 2 g)]
      _ = _ := by rw [eq]
  have ey : (x ∪ (y ∪ z)) ∩ layer b 3 g = y := by
    ext i
    constructor
    · intro h
      obtain ⟨v,l⟩ := mem_inter.mp h
      have t := (mem_union.mp v).resolve_left (fun a =>
        disjoint_left.mp (disj b g).1 (dx a) (mem_union_left _ l))
      exact (mem_union.mp t).resolve_right (fun a =>
        disjoint_left.mp (disj b g).2 l (dz a))
    exact fun h => mem_inter.mpr ⟨mem_union_right _ (mem_union_left _ h),dy h⟩
  have my : (x ∪ (y ∪ z)) ∩ marks b 3 g = y ∩ marks b 3 g := by
    calc
      _ = ((x ∪ (y ∪ z)) ∩ layer b 3 g) ∩ marks b 3 g := by
        rw [inter_assoc,inter_eq_right.mpr (within b 3 g)]
      _ = _ := by rw [ey]
  rw [my,ey,mark,eq,card_union_of_disjoint xyz,card_union_of_disjoint yz,←Nat.add_assoc]
  unfold charge
  rw [prod_union xyz,prod_union yz]
  ring


def planned (S : Marked) (n : ℕ) (rate : ℚ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) :=
  dualScan S.base.two S.two fun i p =>
    dualScan S.base.three S.three fun j w =>
      scan n (unit n rate) fun l => f (i+j+l) i p j w

theorem plannedBound (hu : Width u) (h : Well b g) {rate : ℚ} (on : 1 ≤ rate)
    (pend : 4096 * startRate u b ≤ rate) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) (pos : ∀ i j z a b₁,0 ≤ f i j z a b₁) :
    byCount g u b f ≤ planned (detail b g) (old g b).card rate f := by
  have ordinary (i : ℕ) : 0 ≤ unit (old g b).card rate i := by
    have : 0 ≤ rate := le_trans (by norm_num) on
    unfold unit
    positivity
  rw [markExpand,planned]
  refine dualBound hu h 2 _ (fun _ _ =>
    dualNN fun _ _ => scanNN ordinary fun _ => pos ..) _ ?_
  intro x _
  refine dualBound hu h 3 _ (fun _ _ => scanNN ordinary fun _ => pos ..) _ ?_
  intro y _
  exact scanBound (oldMajor h on pend) (fun _ => pos ..)

def taggedEstimate (u k n : ℕ) (b : Fin 11) (m : Mask) (s : Marked) (V : Trace) :=
  planned s (n-s.base.size) (max 1 (4096*startRate u b.val)) (mixedPrice u k b m s.base.lit V)

theorem tagBound (hu : Width u) (b : Fin 11) (h : Well b.val g) (m : Mask) (k : ℕ)
    (V : Trace) (pos : ∀ j n t c i p z,0 ≤ V j n t c i p z) :
    taggedRoll g u k b m V ≤ taggedEstimate u k (Fintype.card H) b m (detail b.val g) V := by
  have eq : Fintype.card H - (detail b.val g).base.size = (old g b.val).card := by
    change Fintype.card H - (state b.val g).size = _
    have := countTotal g b.val
    omega
  rw [taggedEstimate,eq]
  refine (byMarks b h m u k V pos).trans (plannedBound hu h (le_max_left ..) (le_max_right ..) _ ?_)
  intro n t c i p
  unfold mixedPrice
  split
  · exact le_max_left ..
  exact le_rfl

abbrev FinishTrace := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ

def finishRoll (g : H → Status) (u k : ℕ) (b : Fin 11) (m : Mask) (V : FinishTrace) :=
  ∑ r ∈ Wide.available u b.val g,finalMass g u b m r *
    (if activations g r < k then
      V (live (moved b.val g r)).card (activations g r) (late b.val g r)
        (hits b.val g r) (used b.val g r) (spent b.val g r)
    else 0)

def finishPrice (u k : ℕ) (b : Fin 11) (m : Mask) (live : ℕ)
    (V : FinishTrace) (n t c i p : ℕ) :=
  if n<k then max 0 (evalPowers u b m 1 live n t (fun j => V j n t c i p)) else 0

theorem byFinish (b : Fin 11) (h : Well b.val g) (m : Mask) (u k : ℕ)
    (V : FinishTrace) (pos : ∀ j n t c i p,0 ≤ V j n t c i p) :
    finishRoll g u k b m V ≤ byCount g u b.val (finishPrice u k b m (live g).card V) := by
  have mem : ∀ r ∈ Wide.available u b.val g, entered g r ∈ (univ : Finset (Finset H)) :=
    fun _ _ => mem_univ _
  unfold finishRoll byCount
  rw [←sum_fiberwise_of_maps_to mem]
  conv_rhs =>
    rw [show (eligible b.val g).powerset = univ.filter (fun S => S ⊆ eligible b.val g) by ext; simp,sum_filter]
  refine sum_le_sum fun S _ => ?_
  by_cases sub : S ⊆ eligible b.val g
  · rw [if_pos sub,finishPrice]
    by_cases small : S.card < k
    · rw [if_pos small]
      have nn : 0 ≤ charge g u b.val S :=
        prod_nonneg fun _ _ => mul_nonneg (by norm_num) (Status.ratePos ..)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) nn)
      rw [←powersEval u b m S sub,lineSum,mul_sum,sum_filter]
      refine sum_le_sum fun r hr => ?_
      rw [cut,gateEq sub]
      by_cases e : entered g r=S
      case neg => simp [Masks.ind,e]
      rw [if_pos e]
      have transfer :
          Masks.ind (entered g r = S ∧ allowed g b.val r) * tariff g r 1 *
            History2754.coeff b (Choice.plain ∘ r) m =
            (if allowed g b.val r then tariff g r 1 * History2754.coeff b (Choice.plain ∘ r) m else 0) := by
        by_cases h1 : allowed g b.val r <;> simp [Masks.ind,e,h1]
      rw [transfer]
      have a : activations g r=S.card := congrArg Finset.card e
      rw [a,if_pos small,late,hits,used,spent,e,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [←e];exact finalUpper b h m u r) (pos ..)
    rw [if_neg small,mul_zero]
    refine le_of_eq (sum_eq_zero fun r hr => ?_)
    have a : activations g r=S.card := congrArg Finset.card (show entered g r=S from (mem_filter.mp hr).2)
    rw [a,if_neg small,mul_zero]
  rw [if_neg sub]
  refine le_of_eq (sum_eq_zero fun r hr => ?_)
  have off : finalMass g u b m r=0 := by
    by_contra ok
    exact sub (by rw [←(mem_filter.mp hr).2];exact member (validRow b h m (onRow b h m ok)))
  rw [off,zero_mul]

def finishEstimate (u k n : ℕ) (b : Fin 11) (m : Mask) (s : Marked) (V : FinishTrace) :=
  planned s (n-s.base.size) (max 1 (4096*startRate u b.val)) (finishPrice u k b m s.base.lit V)

theorem finishBound (hu : Width u) (b : Fin 11) (h : Well b.val g) (m : Mask) (k : ℕ)
    (V : FinishTrace) (pos : ∀ j n t c i p,0 ≤ V j n t c i p) :
    finishRoll g u k b m V ≤ finishEstimate u k (Fintype.card H) b m (detail b.val g) V := by
  have eq : Fintype.card H - (detail b.val g).base.size = (old g b.val).card := by
    change Fintype.card H - (state b.val g).size = _
    have := countTotal g b.val
    omega
  rw [finishEstimate,eq]
  refine (byFinish b h m u k V pos).trans (plannedBound hu h (le_max_left ..) (le_max_right ..) _ ?_)
  intro n t c i p
  unfold finishPrice
  split
  · exact le_max_left ..
  exact le_rfl



end Cohorts.Offset
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
