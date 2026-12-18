import Uniform2754ChainRimWarmLift
import Uniform2754ChainRimWarmBridge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment Bands
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run} {g : H → Status} {u : ℕ}
    {E G : Type} [Fintype E] [Fintype G] [DecidableEq G]

/-- A direct idle owner still meets the strongest reserve used in the assignment proof. -/
theorem quotedAt {p : H → Run} (ok : Well 7 g) (hr : p ∈ Wide.available u 7 g)
    (j : darkLabels g (Choice.plain ∘ p) b) :
    quoted 256 (Warm.basicWeight (status g (Choice.plain ∘ p) b j.val) 1)
      (1,dormant g (Choice.plain ∘ p) b j) := by
  have bound : (fee g (Choice.plain ∘ p) b j:ℚ) ≤ 8 := by
    unfold fee
    split_ifs <;> norm_num
  have z := cap ok hr j
  simp only [quoted,dormant,unspentFee,one_mul]
  refine ⟨zero_le_one,Warm.assignedNN _ zero_le_one,zero_le_one,le_rfl,?_,z⟩
  change (↑(256:ℕ):ℚ) * _ ≤ 1
  push_cast
  linarith only [z,bound]

theorem legacy (v : Status) (h : v.live ≠ true) :
    quoted 256 (Warm.basicWeight v 1) (1,unspentFee (endUnits v)) := by
  have bound : (endUnits v:ℚ) ≤ 8 := by
    cases v <;> simp only [endUnits] <;> (try split) <;> norm_num
  have z : Warm.basicWeight v 1 true ≤ (endUnits v:ℚ) / 2048 := by
    refine (Warm.discount v true).trans ?_
    simp [Flex.basicWeight,Flex.assigned,h,Partial.density]
  simp only [quoted,unspentFee,one_mul]
  refine ⟨zero_le_one,Warm.assignedNN _ zero_le_one,zero_le_one,le_rfl,?_,z⟩
  change (↑(256:ℕ):ℚ) * _ ≤ 1
  push_cast
  linarith only [z,bound]

variable [DecidableEq D] [DecidableEq E]
    (h : Clear g r b) (B : Finset G)
    (x : Side (D ⊕ E) (↥(Assignment.common r b)) (↥(Assignment.extra r b)) B)

local notation "row0" => (Assignment.pack B x)
local notation "ts" => (later h row0)
local notation "idle0" => (rest (Function.Embedding.trans (Prod.fst x) (pool h)) ts)

theorem priced :
    ((idle0).toList.map (dormant g r b)).Perm
      (sleepers (Fintype.card (darkLabels g r b) -
         ((Assignment.common r b).card + (Assignment.extra r b).card))
       (Fintype.card (darkLabels g r b) -
         (Fintype.card (D ⊕ E) + Fintype.card G - (earlyShared x).card))
       ((∑ j,high g r b j) - (∑ n ∈ Assignment.support x,high g r b (pool h n)) -
        B.card)) := by
  refine noClip ?_ (grouped h B x)
  have highCount : (∑ i ∈ B,high g r b (ts i)) = B.card := by
    have hx : (∑ i ∈ B,high g r b (ts i)) = ∑ _ ∈ B,(1:ℕ) := by
      apply sum_congr rfl
      intro i hi
      apply highExtra
      change nextSide (Assignment.common r b) (eligibleLate b) ((row0).2 i) ∈ Assignment.extra r b
      rw [readPack,dif_pos hi]
      exact (x.2.2 ⟨i,hi⟩).property
    simpa using hx
  have eq := idleSum h B x (high g r b)
  rw [highCount] at eq
  rw [←hotLeft h B x,←eq]
  refine sum_le_sum ?_
  intro i _
  rcases shape i with ⟨a,c,_⟩|⟨a,c,_⟩|⟨a,c,_⟩ <;> omega
#print axioms priced
#print axioms quotedAt

theorem mediumStep (l m t c j : ℕ) :
    atRates l (m+1) t c j = atRates l m t c j + atRates l m t c (j+1) / 512 := by
  induction t generalizing j with
  | zero => exact mediumAt ..
  | succ t ih =>
    rw [hotAt,hotAt l m t c j,hotAt l m t c (j+1),ih,ih]
    ring

theorem lowStep (l m t c j : ℕ) :
    atRates (l+1) m t c j = atRates l m t c j + atRates l m t c (j+1) / 2048 := by
  induction m generalizing j with
  | zero =>
    induction t generalizing j with
    | zero => exact lowAt ..
    | succ t ih =>
      rw [hotAt,hotAt l 0 t c j,hotAt l 0 t c (j+1),ih,ih]
      ring
  | succ m ih =>
    rw [mediumStep,mediumStep l m t c j,mediumStep l m t c (j+1),ih,ih]
    ring

theorem table (c j n k t : ℕ) (hk : k ≤ n) (ht : t ≤ k) :
    Signed.mix (sleepers t n k) (ChainRim.price c) j = atRates (n-k) (k-t) t c j := by
  unfold atRates
  rw [show n-k+(k-t)+t=n by omega,show k-t+t=k by omega,sleepEq ht]

