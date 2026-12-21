import Uniform2754ChainLateProofDpGap
import Uniform2754ChainLateProofTraceEligible

/-! Classify the actual eligible set as an empty, group or fresh test. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}
open CensusDp

def testCode (C V E : Finset (Fin n)) : ℕ :=
  if E = ∅ then 3 else if E ⊆ C then 2 else if E ⊆ V then 1 else 0

theorem eligible_seen {u : ℕ} (hu : u < j) (i : Fin n)
    (m : i ∈ eligibility k x y a u) : reached k x (y i) a i (u+1) := by
  rw [eligibility,dif_pos hu] at m
  apply next_iff.mpr
  split at m
  · unfold smallGroup at m
    split at m
    · exact mem_union.mpr (.inl m)
    · simp at m
  · exact mem_union.mpr (.inr (mem_sdiff.mp (mem_filter.mp m).1).1)

theorem group_update {M C V : Finset (Fin n)} (sub : C ⊆ V) (old : M ∩ V ⊆ C) :
    Update M (smallGroup C) V (testCode C V (smallGroup C)) C.card := by
  by_cases e : smallGroup C = ∅
  · exact .inl ⟨if_pos e,e⟩
  have eq : smallGroup C = C := by
    unfold smallGroup at e ⊢
    split
    · rfl
    next h => exact False.elim (e (if_neg h))
  right; right
  rw [eq] at e ⊢
  exact ⟨by simp [testCode,e],rfl,sub,old⟩

theorem eligible_update (plan : admissibleStops k x y a r) {t : ℕ} (hi : t ≤ j) :
    let A := eligibility k x y a
    let C := retained k x y a t
    let V := retained k x y a (t+1)
    Update (tracked A (t/4) t) (A t) V (testCode C V (A t)) C.card := by
  let A := eligibility k x y a
  have valid : ∀ u < t, ∀ i ∈ A u, reached k x (y i) a i (u+1) :=
    fun _ h => eligible_seen (lt_of_lt_of_le h hi)
  have old : tracked A (t/4) t ∩ retained k x y a (t+1) ⊆ retained k x y a t := by
    rw [←tracked_survivors plan t valid]
    exact fun _ h => (mem_inter.mp (mem_inter.mp h).2).1
  dsimp only
  by_cases lt : t < j
  · rw [eligibility,dif_pos lt]
    split
    next h => exact group_update h.2.2.2 old
    next =>
      let E := (fresh k x y a t).filter fun i => a ⟨t,lt⟩ = .inl (i,false)
      by_cases empty : E = ∅
      · exact .inl ⟨if_pos empty,empty⟩
      obtain ⟨i,m⟩ := nonempty_iff_ne_empty.mpr empty
      have one : E = {i} := by
        ext q
        rw [mem_singleton]
        refine ⟨fun h => ?_,fun e => e.symm ▸ m⟩
        exact congrArg Prod.fst (Sum.inl.inj ((mem_filter.mp h).2.symm.trans (mem_filter.mp m).2))
      have hit := (mem_sdiff.mp (mem_filter.mp m).1).1
      have off := (mem_filter.mp hit).2.2
      have freshMask := disjoint_left.mp (tracked_away plan t valid).symm hit
      refine .inr (.inl ⟨i,one,freshMask,?_⟩)
      change (testCode _ _ E = 0 ∧ _) ∨ (testCode _ _ E = 1 ∧ _)
      by_cases join : i ∈ retained k x y a (t+1)
      · right; exact ⟨by simp [testCode,one,off,join],join⟩
      · left; exact ⟨by simp [testCode,one,off,join],join⟩
  · have e : t = j := by omega
    subst t
    rw [eligibility,dif_neg (lt_irrefl _),if_pos rfl]
    exact group_update (fun _ hi => (finalCenter plan hi).1) old

theorem eligible_next (plan : admissibleStops k x y a r) {t : ℕ} (hi : t ≤ j)
    (pending : Bool) (count flags bucket : ℕ) :
    let A := eligibility k x y a
    let C := retained k x y a t
    let V := retained k x y a (t+1)
    let p := resultMasks A (t/4) t C (C ∩ V) (testCode C V (A t)) C.card
    CensusDp.normalize ⟨V.card,pending,count,flags,p.1,p.2,bucket⟩ =
      ⟨V.card,pending,count,flags,liveList A (t/4) (t+1) V,deadList A (t/4) (t+1) V,bucket⟩ := by
  have valid : ∀ u < t, ∀ i ∈ eligibility k x y a u, reached k x (y i) a i (u+1) :=
    fun _ h => eligible_seen (lt_of_lt_of_le h hi)
  exact next_history rfl inter_subset_left (tracked_survivors plan t valid)
    (eligible_update plan hi) pending count flags bucket

theorem group_code (C V : Finset (Fin n)) :
    testCode C V (smallGroup C) = (if 0 < C.card && C.card ≤ 3 then 2 else 3) := by
  by_cases small : C.card ≤ 3
  · by_cases empty : C = ∅
    · simp [empty,testCode,smallGroup]
    · have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      simp [testCode,smallGroup,small,empty,pos]
  · simp [testCode,smallGroup,small]

theorem last_code :
    testCode (retained k x y a j) (retained k x y a (j+1)) (eligibility k x y a j) =
      (if 0 < (retained k x y a j).card && (retained k x y a j).card ≤ 3 then 2 else 3) := by
  rw [eligibility,dif_neg (lt_irrefl _),if_pos rfl,group_code]

#print axioms eligible_update
#print axioms eligible_next
#print axioms last_code
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
