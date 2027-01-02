import Uniform2754OrdinaryHistoryProbePickBandsPlanned
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


theorem taggedFollow (b : Fin 11) (h : Well b.val g) (u k a : ℕ)
    (next : ℕ → Marked → ℚ) :
    priced g u k b ∅ (fun y =>
      next (max a (Paired.History2754Arrival.count g y))
        (detail (b.val+1) (afterwards b.val g defer y))) =
      taggedRoll g u k b ∅ (fun j n t c z =>
        next (max a n) ((detail b.val g).step j n t c z)) := by
  unfold priced taggedRoll
  refine sum_congr rfl fun r hr => ?_
  by_cases ok : transition g u b ∅ r=0
  · rw [ok,zero_mul,zero_mul]
  have e := nextMarks h hr b rfl ∅ ok
  simp only [moved] at e ⊢
  rw [e]

def markedTotal (u k n : ℕ) (E : ℕ → Marked → ℚ) : ℕ → ℕ → Marked → ℚ
  | 0 => fun a s => max 0 (E a s)
  | p+1 => fun a s => max 0 (taggedEstimate u k n ⟨7-(p+1),by omega⟩ ∅ s
      (fun j m t c z => markedTotal u k n E p (max a m) (s.step j m t c z)))

def markedInitial (u k n : ℕ) (E : ℕ → Marked → ℚ) (i : ℕ) :=
  if i=0 then 0 else markedTotal u k n E 7 0 ⟨⟨i,0,0,0⟩,0,0,0⟩

theorem markedNN (u k n : ℕ) (E : ℕ → Marked → ℚ) (p a : ℕ) (s : Marked) :
    0 ≤ markedTotal u k n E p a s := by
  cases p <;> rw [markedTotal] <;> exact le_max_left ..

def TaggedTerminal (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band) (E : ℕ → Marked → ℚ) :=
  ∀ a g, Well 7 g → directRun u k d C j 0 a g ≤ E a (detail 7 g)

theorem markedRoot (hu : Width u) {d : Fin 4} {C : RowCost H} {j : Band}
    {E : ℕ → Marked → ℚ} (cert : TaggedTerminal u k d C j E) :
    RootClaim u k d C j (markedInitial u k (Fintype.card H) E) := by
  let n := Fintype.card H
  let Q (b a : ℕ) (g : H → Status) := markedTotal u k n E (7-b) a (detail b g)
  refine ⟨Q,⟨?_,?_⟩,?_,?_⟩
  · intro a g h
    exact (cert a g h).trans (le_max_right ..)
  · intro b hb a g h
    let next := markedTotal u k n E (7-(b.val+1))
    apply (taggedFollow b h u k a next).trans_le
    refine (tagBound hu b h ∅ k _ (fun _ _ _ _ _ => markedNN ..)).trans ?_
    unfold Q
    conv_rhs => rw [show 7-b.val = 7-(b.val+1)+1 by omega,markedTotal]
    have eq : (⟨7-(7-(b.val+1)+1),by omega⟩ : Fin 11)=b := Fin.ext (by dsimp;omega)
    rw [eq]
    exact le_max_right ..
  · simp [markedInitial]
  intro K h
  have zero : detail 0 (Paired.rootGroup K) = ⟨⟨K.card,0,0,0⟩,0,0,0⟩ := by
    simp [detail,stable,marks]
  unfold Q
  rw [zero,markedInitial,if_neg (card_pos.mpr h).ne']

abbrev TaggedDeck := Fin 3 → ℕ → Fin 4 → ℕ → Marked → ℚ

def taggedRate (E : TaggedDeck) : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else ∑ d : Fin 4, Load.unitCap k *
    rootMix (Event.width k) (i.val+1) (markedInitial (Event.width k) 26 (i.val+1) (E k (i.val+1) d))

theorem taggedBound (C : Costs) {j : Band} (direct : j.val < 3) (E : TaggedDeck)
    (cert : ∀ k n, 3 ≤ n → n ≤ 28 → ∀ d,
      TaggedTerminal (Event.width k) 26 d (C k n d) j (E k n d)) :
    tableCost (bill C 26 j) ≤ tableCost (taggedRate E) := by
  refine directRateBound direct (fun k n d => markedInitial (Event.width k) 26 n (E k n d)) ?_
  intro k n l hi d
  have hu : Width (Event.width k) := by fin_cases k <;> unfold Width <;> decide
  have p := markedRoot hu (cert k n l hi d)
  rw [Fintype.card_fin] at p
  exact p

#print axioms taggedBound
end Cohorts
end

variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def finalMass (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (r : H → Run) :=
  (∏ j,Wide.fee u b.val (g j) (r j)) * History2754.coeff b (Choice.plain ∘ r) m

theorem coeffNN (b : Fin 11) (m : Mask) (r : H → Run) :
    0 ≤ History2754.coeff b (Choice.plain ∘ r) m := by
  rw [← rankOnce]
  exact div_nonneg (sum_nonneg fun _ _ => nonnegAvg _) (by positivity)

theorem massNN (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (r : H → Run) :
    0 ≤ finalMass g u b m r :=
  mul_nonneg (prod_nonneg fun _ _ => Paired.costPos ..) (coeffNN ..)

theorem feeLe (g : Status) (u b : ℕ) (r : Run) (v : Bool) :
    Wide.fee u b g r ≤ Paired.cost g u b v (.plain r) := by
  unfold Wide.fee Paired.cost
  split
  · exact le_rfl
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg (Status.ratePos ..)
    (Nat.cast_nonneg _)) (by norm_num))
  apply Nat.cast_le.mpr
  simp only [prepaid,if_true,Choice.radius]
  split_ifs <;> decide

theorem massLe (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (r : H → Run) :
    finalMass g u b m r ≤ transition g u b m r := by
  rw [finalMass,transition,←sends]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod (fun _ _ => Paired.costPos ..) (fun _ _ => feeLe ..)) (coeffNN ..)

theorem onRow (b : Fin 11) (h : Well b.val g) (m : Mask)
    (ok : finalMass g u b m r ≠ 0) : transition g u b m r ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (massNN ..) (Ne.symm ok)) (massLe ..))

theorem finalUpper (b : Fin 11) (h : Well b.val g) (m : Mask) (u : ℕ) (r : H → Run) :
    finalMass g u b m r ≤ charge g u b.val (entered g r) *
      (if allowed g b.val r then tariff g r 1 * History2754.coeff b (Choice.plain ∘ r) m else 0) := by
  split
  · have eq : (∏ j,Wide.fee u b.val (g j) (r j)) = paidSend g u b.val r 1 := by
      simp [paidSend]
    rw [finalMass,eq,splitPayment,mul_assoc]
    refine mul_le_mul_of_nonneg_right (topTicket h u r) (mul_nonneg ?_ (coeffNN ..))
    simp only [tariff,ite_self,mul_one]
    exact prod_nonneg fun _ _ => by unfold unitFee;split_ifs <;> positivity
  rename_i no
  rw [mul_zero]
  exact le_of_eq (Classical.byContradiction fun z => no (validRow b h m (onRow b h m z)))

#print axioms finalUpper
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
