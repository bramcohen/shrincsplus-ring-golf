import Uniform2754ChainRimIdle
import Uniform2754ChainRimEarly
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}

open Wide.History2754.Witness.Repeated


open Bands
variable {g : H → Status} {u : ℕ} {E G : Type} [Fintype E] [Fintype G] [DecidableEq G]


variable [DecidableEq D] [DecidableEq E]
    (h : Clear g r b) (B : Finset G)
    (x : Side (D ⊕ E) (↥(Assignment.common r b)) (↥(Assignment.extra r b)) B)


local notation "row0" => (Assignment.pack B x)
local notation "ts" => (later h row0)
local notation "idle0" => (rest (Function.Embedding.trans (Prod.fst x) (pool h)) ts)


def sleepers (n k : ℕ) := List.replicate k (unspentFee 8) ++ List.replicate (n-k) (unspentFee 1)

theorem binary {J : Type} [DecidableEq J] (U : Finset J) (f : J → Cost) (w : J → ℕ)
    (cond : ∀ j ∈ U,(w j = 1 ∧ f j = unspentFee 8) ∨ (w j = 0 ∧ f j = unspentFee 1)) :
    (U.toList.map f).Perm (sleepers U.card (∑ j ∈ U,w j)) := by
  let p := fun j => decide (w j = 1)
  let high := U.toList.filter p
  let low := U.toList.filter (fun j => !p j)
  have eq : (high++low).Perm U.toList := List.filter_append_perm p _
  have h (j) (hj : j ∈ high) : w j = 1 ∧ f j = unspentFee 8 := by
    obtain ⟨m,v⟩ := List.mem_filter.mp hj
    have a : w j = 1 := of_decide_eq_true v
    exact (cond j (mem_toList.mp m)).resolve_right fun t => by have := t.1; omega
  have l (j) (hj : j ∈ low) : w j = 0 ∧ f j = unspentFee 1 := by
    obtain ⟨m,v⟩ := List.mem_filter.mp hj
    have a : w j ≠ 1 := by simpa [p] using v
    exact (cond j (mem_toList.mp m)).resolve_left fun t => a t.1
  have amount : ∑ j ∈ U,w j = high.length := by
    have len := (eq.map w).sum_eq
    rw [List.map_append,List.map_eq_replicate_iff.mpr (fun j hj => (h j hj).1),
      List.map_eq_replicate_iff.mpr (fun j hj => (l j hj).1),←List.sum_toFinset w U.nodup_toList] at len
    simpa using len.symm
  have count : U.card - high.length = low.length := by
    have len := eq.length_eq
    simp only [List.length_append,length_toList] at len
    omega
  unfold sleepers
  rw [amount,count,←List.map_eq_replicate_iff.mpr (fun j hj => (h j hj).2),
    ←List.map_eq_replicate_iff.mpr (fun j hj => (l j hj).2),←List.map_append]
  exact (eq.map f).symm

def high (g : H → Status) (r : H → Choice) (b : H → Run) (j : darkLabels g r b) :=
  if endUnits (status g r b j.val) = 8 then (1:ℕ) else 0

theorem dormantClass (j : darkLabels g r b) :
    (high g r b j = 1 ∧ dormant g r b j = unspentFee 8) ∨
    (high g r b j = 0 ∧ dormant g r b j = unspentFee 1) := by
  have dark : (status g r b j.val).live ≠ true := j.property
  unfold high dormant
  cases e : status g r b j.val with
  | centered => exact (dark (by rw [e]; rfl)).elim
  | pending => simp [endUnits]
  | released a i p m => simp only [endUnits]; split <;> simp

theorem highExtra (j : darkLabels g r b) (hj : j.val ∈ Assignment.extra r b) : high g r b j = 1 := by
  obtain ⟨late,notCommon⟩ := mem_sdiff.mp hj
  have dark : b j.val = .dark := (mem_filter.mp late).2
  have hit : (r j.val).shape ≠ .dark := by
    intro e
    have quiet : r j.val = .plain .dark := by
      cases f : r j.val with
      | plain p => rw [f] at e; exact congrArg Choice.plain e
      | muted a l t => rw [f] at e; contradiction
    exact notCommon (mem_filter.mpr ⟨mem_univ _,quiet,dark⟩)
  have inactive : (status g r b j.val).live ≠ true := j.property
  have stat : status g r b j.val = afterwards 7 g defer r j.val := by
    simp only [status,Wide.plainAfter,dark,Status.after,Choice.shape,if_true]
  unfold high
  rw [stat] at inactive ⊢
  unfold afterwards Status.after at inactive ⊢
  rw [if_neg hit] at inactive ⊢
  by_cases e : ((r j.val).shape.atSlot 3).live = true
  · rw [if_pos e] at inactive
    exact (inactive rfl).elim
  rw [if_neg e,endUnits]
  split_ifs <;> omega

theorem grouped :
    ((idle0).toList.map (dormant g r b)).Perm
      (sleepers (Fintype.card (darkLabels g r b) -
         (Fintype.card (D ⊕ E) + Fintype.card G - (earlyShared x).card))
       ((∑ j,high g r b j) - (∑ n ∈ Assignment.support x,high g r b (pool h n)) -
        B.card)) := by
  have p := binary idle0 (dormant g r b) (high g r b) (fun j _ => dormantClass j)
  rw [idleSum h B x,idleCount h B x] at p
  have ex (i : G) (hi : i ∈ B) : high g r b (ts i) = 1 := by
    apply highExtra
    change nextSide (Assignment.common r b) (eligibleLate b) ((row0).2 i) ∈ Assignment.extra r b
    rw [readPack,dif_pos hi]
    exact (x.2.2 ⟨i,hi⟩).property
  have eq : (∑ i ∈ B,high g r b (ts i)) = B.card := by
    have hx : (∑ i ∈ B,high g r b (ts i)) = ∑ _ ∈ B,(1:ℕ) := Finset.sum_congr rfl ex
    simpa using hx
  rw [eq] at p
  exact p

#print axioms grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
