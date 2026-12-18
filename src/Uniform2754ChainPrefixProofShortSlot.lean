import Uniform2754ChainPrefixProofShortCenter
import Uniform2754ChainRepairGapClipSingle
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

def shortOff (i : Fin 4) :=
  if i.val≤c then feeVisitor b.val t i + (feeSender b.val false t i +
    ((after i).map (fun j => if j=4 then closeSpan b.val t (2^(3-c)*R) (i.val+1)
      else cutSpan b c t (i.val+1) j)).sum) else 0

theorem shortJoin (h : ∀ j,t j≤cap b.val+1) (i : Fin 4) (hi : i.val≤c)
    (j : ℕ) (hj : j ∈ after i) :
    shortField b c .pending (some (side i)) t R (.plain (.joins i.val j)) =
    if j=4 then closeSpan b.val t (2^(3-c)*R) (i.val+1)
      else cutSpan b c t (i.val+1) j := by
  obtain ⟨a,w⟩ := validAfter i j hj
  have pay := joinFee b.val false t (2^(3-c)*R) i j a w h
  unfold slotFee feeJoin at pay
  by_cases e : j=4
  · have ok : admits c (.plain (.joins i.val j)) := by
      right
      refine ⟨hi,Or.inl ?_⟩
      subst j
      fin_cases i <;> rfl
    rw [trimmed b c t R _ _ _ ok]
    simpa only [e,↓reduceIte] using pay
  rw [if_neg e,cutSpan]
  split
  · have ok : admits c (.plain (.joins i.val j)) := by
      right
      refine ⟨hi,Or.inr ?_⟩
      simp only [Choice.shape,Run.finalBit];omega
    rw [trimmed b c t R _ _ _ ok]
    simpa only [if_neg e] using pay
  apply rejected
  have ne : i.val≠3 := by omega
  have ns : ¬ 3 < i.val := by omega
  have nj : ¬ 3 < j := by omega
  simp [admits,Choice.shape,Run.atSlot,Event.live,Run.finalBit,Run.first,ne,Ne.symm ne,ns,nj]
  split_ifs <;> simp [Event.live] <;> omega

theorem shortOffEq (h : ∀ j,t j≤cap b.val+1) (i : Fin 4) :
    sDigit b c t R i = shortOff b c t R i := by
  rw [shortOff]
  split
  next hi =>
    let F := shortField b c .pending (some (side i)) t R
    have visit : F (.plain (.visit i.val)) = feeVisitor b.val t i := by
      unfold F
      rw [trimmed b c t R _ _ _ (by simp [admits,Choice.shape,Run.first,Run.finalBit,hi])]
      exact visitor _ _ _ _ _ h
    have send : F (.plain (.send i.val)) = feeSender b.val false t i := by
      unfold F
      rw [trimmed b c t R _ _ _ (by simp [admits,Choice.shape,Run.first,Run.finalBit,hi])]
      exact sender _ _ _ _ _ h
    rw [sDigit,slotItems,inRuns,afterStreaks]
    simp only [List.map_cons,List.sum_cons,show shortField b c .pending (some (side i)) t R = F from rfl,
      visit,send,List.map_map]
    congr 3
    apply List.map_congr_left
    exact fun j hj => shortJoin b c t R h i hi j hj
  next hi =>
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    have off : q.shape.first=i.val ∧ q.shape ≠ .dark := by
      have check : ∀ r : Fin 4, ∀ x ∈ slotItems r, x.shape.first=r.val ∧ x.shape≠.dark := by decide
      exact check _ _ hq
    apply rejected
    simp [admits,off.1,off.2,hi]

#print axioms shortOffEq
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
