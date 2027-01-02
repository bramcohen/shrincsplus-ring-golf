import Uniform2754OrdinaryHistoryProbePickBandsFinalMass
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


abbrev FinishTrace := ℕ → ℕ → ℕ → ℕ → ℚ

def finishRoll (g : H → Status) (u k : ℕ) (b : Fin 11) (m : Mask) (V : FinishTrace) :=
  ∑ r ∈ Wide.available u b.val g,finalMass g u b m r *
    (if activations g r < k then
      V (live (moved b.val g r)).card (activations g r) (late b.val g r)
        (hits b.val g r)
    else 0)

def finishPrice (u k : ℕ) (b : Fin 11) (m : Mask) (live : ℕ)
    (V : FinishTrace) (n t c : ℕ) :=
  if n<k then max 0 (evalPowers u b m 1 live n t (fun j => V j n t c)) else 0

theorem byFinish (b : Fin 11) (h : Well b.val g) (m : Mask) (u k : ℕ)
    (V : FinishTrace) (pos : ∀ j n t c,0 ≤ V j n t c) :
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
      rw [a,if_pos small,late,hits,e,←mul_assoc]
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
    (V : FinishTrace) (pos : ∀ j n t c,0 ≤ V j n t c) :
    finishRoll g u k b m V ≤ finishEstimate u k (Fintype.card H) b m (detail b.val g) V := by
  have eq : Fintype.card H - (detail b.val g).base.size = (old g b.val).card := by
    change Fintype.card H - (state b.val g).size = _
    have := countTotal g b.val
    omega
  rw [finishEstimate,eq]
  refine (byFinish b h m u k V pos).trans (plannedBound hu h (le_max_left ..) (le_max_right ..) _ ?_)
  intro n t c
  unfold finishPrice
  split
  · exact le_max_left ..
  exact le_rfl


#print axioms finishBound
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


abbrev EndPrices := Mask → FinishTrace

def profile (z : H → Run) (g : H → Status) (Y : FinishTrace) :=
  Y (live (moved 8 g z)).card (activations g z) (late 8 g z) (hits 8 g z)

def cover (g : H → Status) (u k : ℕ) (F : (H → Run) → ℚ)
    (Y : EndPrices) :=
  ∀ z ∈ Wide.available u 8 g,activations g z < k →
    0 < (∏ j,Wide.fee u 8 (g j) (z j)) →
    F z ≤ ∑ v : Mask,History2754.coeff 8 (Choice.plain ∘ z) v * profile z g (Y v)

theorem feeMove (g : H → Status) (u k : ℕ) (F : (H → Run) → ℚ)
    (Y : EndPrices) (p : cover g u k F Y) :
    plainKeep u 8 k g F ≤ ∑ v : Mask,finishRoll g u k 8 v (Y v) := by
  unfold plainKeep finishRoll
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun z hz => ?_
  have nn : 0 ≤ (∏ j,Wide.fee u 8 (g j) (z j)) :=
    prod_nonneg fun _ _ => Paired.costPos ..
  by_cases low : activations g z < k
  · have old : Paired.History2754Arrival.count g (Choice.plain ∘ z) < k := low
    rw [if_pos old]
    simp only [if_pos low,finalMass,show (8:Fin 11).val = 8 by rfl]
    cases nn.eq_or_lt with
    | inl e => simp [←e]
    | inr h =>
      refine (mul_le_mul_of_nonneg_left (p z hz low h) nn).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun v _ => ?_
      unfold profile
      rw [←mul_assoc]
  have old : ¬ Paired.History2754Arrival.count g (Choice.plain ∘ z) < k := low
  simp only [if_neg old,if_neg low,mul_zero,sum_const_zero,le_refl]

def finalPrice (u k n : ℕ) (s : Marked) (Y : EndPrices) :=
  ∑ v : Mask,finishEstimate u k n 8 v s (Y v)

theorem endBound (hu : Width u) (h : Well 8 g) (k : ℕ) (F : (H → Run) → ℚ)
    (Y : EndPrices) (p : cover g u k F Y) (pos : ∀ v j n t c,0 ≤ Y v j n t c) :
    plainKeep u 8 k g F ≤ finalPrice u k (Fintype.card H) (detail 8 g) Y :=
  (feeMove g u k F Y p).trans (sum_le_sum fun v _ =>
    finishBound hu 8 h v k (Y v) (pos v))

#print axioms endBound
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


abbrev WordPrice := Marked → Mask → ℕ → ℕ → ℕ → ℕ → ℕ → EndPrices

def light (j : Band) (a : ℕ) (Y : EndPrices) : EndPrices :=
  fun v i n t c => if tag false ∅ (max a n)=j then max 0 (Y v i n t c) else 0

def lookup (g : H → Status) (r : H → Run) (m : Mask) (Y : WordPrice) :=
  Y (detail 7 g) m (live (moved 7 g r)).card (activations g r) (late 7 g r)
    (hits 7 g r) (sent r)

def PlainChecks (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band) (Y : WordPrice) :=
  ∀ (a : ℕ) g,Well 7 g → ∀ m ∈ first d,∀ r ∈ Wide.available u 7 g,
    0 < transition g u 7 m r → activations g r < k →
    ∀ z ∈ Wide.available u 8 (moved 7 g r),activations (moved 7 g r) z < k →
      0 < (∏ x,Wide.fee u 8 (moved 7 g r x) (z x)) →
      tag false ∅ (max (max a (activations g r)) (activations (moved 7 g r) z)) = j →
      limitedRow C m g (Choice.plain ∘ r) z ≤
        ∑ v : Mask,History2754.coeff 8 (Choice.plain ∘ z) v *
          max 0 (profile z (moved 7 g r) (lookup g r m Y v))

def nextPrice (u k n : ℕ) (j : Band) (s : Marked) (m : Mask) (a : ℕ)
    (Y : WordPrice) : Trace := fun l p t c z =>
  max 0 (finalPrice u k n (s.step l p t c z) (light j (max a p) (Y s m l p t c z)))

theorem priceCheck (hu : Width u) {d : Fin 4} {C : RowCost H} {j : Band} {Y : WordPrice}
    (cert : PlainChecks u k d C j Y) (a : ℕ) (h : Well 7 g) {m : Mask}
    (hm : m ∈ first d) (mem : r ∈ Wide.available u 7 g) (ok : 0 < transition g u 7 m r)
    (small : activations g r < k) :
    last u k C false ∅ a j m g (Choice.plain ∘ r) ≤
      nextPrice u k (Fintype.card H) j (detail 7 g) m a Y
        (live (moved 7 g r)).card (activations g r) (late 7 g r) (hits 7 g r) (sent r) := by
  unfold nextPrice
  refine le_trans ?_ (le_max_right ..)
  rw [←nextMarks h mem 7 rfl m ok.ne']
  unfold last
  refine endBound hu (wellStep h r mem) k _
    (light j (max a (activations g r)) (lookup g r m Y)) ?_ ?_
  · intro z hz l pos
    have eq := cert a g h m hm r mem ok small z hz l pos
    change (if tag false ∅ (max (max a (activations g r)) (activations (moved 7 g r) z)) = j
      then limitedRow C m g (Choice.plain ∘ r) z else 0) ≤
        ∑ v : Mask,History2754.coeff 8 (Choice.plain ∘ z) v *
          profile z (moved 7 g r) (light j (max a (activations g r)) (lookup g r m Y) v)
    split
    · rename_i e
      simpa only [light,profile,if_pos e] using eq e
    rename_i e
    simp only [light,profile,if_neg e,mul_zero,sum_const_zero,le_refl]
  intro v i n t c
  unfold light
  split
  · exact le_max_left ..
  exact le_rfl

#print axioms priceCheck
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def matrixEnd (u k n : ℕ) (j : Band) (d : Fin 4) (Y : WordPrice)
    (a : ℕ) (s : Marked) :=
  max 0 (∑ m ∈ first d,taggedEstimate u k n 7 m s (nextPrice u k n j s m a Y))

theorem matrixBill (hu : Width u) {d : Fin 4} {C : RowCost H} {j : Band} {Y : WordPrice}
    (cert : PlainChecks u k d C j Y) :
    TaggedTerminal u k d C j (matrixEnd u k (Fintype.card H) j d Y) := by
  intro a g h
  rw [directRun,matrixEnd]
  apply max_le_max le_rfl
  refine sum_le_sum fun m hm => ?_
  refine le_trans ?_ (tagBound hu 7 h m k _ (fun _ _ _ _ _ => le_max_left ..))
  unfold priced taggedRoll
  refine sum_le_sum fun r hr => ?_
  rcases (transferPos g u 7 m r).eq_or_lt with e|ok
  · rw [←e,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ ok.le
  split
  · exact priceCheck hu cert a h hm hr ok ‹_›
  exact le_rfl

abbrev Tables := Fin 3 → ℕ → Fin 4 → WordPrice

def directEstimate (j : Band) (Y : Tables) :=
  taggedRate fun k n d => matrixEnd (Event.width k) 26 n j d (Y k n d)

theorem matrixBound (C : Costs) {j : Band} (direct : j.val < 3) (Y : Tables)
    (cert : ∀ k n, 3 ≤ n → n ≤ 28 → ∀ d,
      PlainChecks (Event.width k) 26 d (C k n d) j (Y k n d)) :
    tableCost (bill C 26 j) ≤ tableCost (directEstimate j Y) := by
  unfold directEstimate
  apply taggedBound C direct
  intro k n lo hi d
  have hu : Width (Event.width k) := by fin_cases k <;> unfold Width <;> decide
  have p := matrixBill hu (cert k n lo hi d)
  rw [Fintype.card_fin] at p
  exact p

#print axioms matrixBound
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
