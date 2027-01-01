import R2Enlarged2752

/-! See R2Enlarged2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Uniform2752.CapRowBounds (rowMod rowChildCap label120 deltaCap deltaFormula)
open Uniform2752.GiveUp.LogRows.Orders (Causal FreshAt coupleEquiv coupleEquiv_fresh)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

open Uniform2752.GiveUp.LogRows.Orders (RootModel Upper Owner lowBits slotBucketOvf
  slot_bucket_le slot_repeatsCap RepeatsCap)
open ShrincsGolfCandidate.Match (pr pr_or pr_mono)
open Uniform2752.JoinTails (Fixed exponent any_short_le)
open Uniform2753.CountScreen.Rates (loss)
open Uniform2754.Shortage (profile)
variable {J V : Type} [Fintype J] [DecidableEq J] {sp : DrawSplit J} {i : Fin 4}

theorem upper_sharp {Ω : Type} [Fintype Ω] {k : Fin 3} {E : Ω → Prop} (old : Upper k E) :
    pr E ≤ 255 * (1023 / 2 ^ (exponent k + 10)) + 1 / 2^87 := by
  obtain ⟨a,sites,x,proj⟩ := old
  let fail := fun t : Fin a → Fin (2^120) => ∃ j, (x j).short t
  let cover := Fixed.cover sites x (by decide : 2^119 ≤ (2:ℕ)^120) fail
    (fun _ => False) (by simp [pr]) (fun _ hs => Or.inl hs)
  refine proj.le.trans ?_
  have incl : ∀ t, fail t → (∃ j, (cover.draws j).short t) ∨ cover.remainder t :=
    fun t h => (cover.covers t h).resolve_right (fun h => h)
  exact (pr_mono incl).trans ((pr_or _ _).trans
    (add_le_add (any_short_le cover.sites cover.draws) cover.remainder_le))

open Uniform2754.Shortage (bill bill32 bill64 pairs short zero root first second owner16)

theorem owner_sharp {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64) :
    Uniform2754.Shortage.loss 722181 (profile u) ≤ 39 * 1023 / 2^46 := by
  have le : Uniform2754.Shortage.loss 722181 (profile u) ≤ bill u :=
    le_add_of_nonneg_right (by positivity : (pairs (profile u) : ℝ) / 2^126 ≥ 0)
  rcases hu with rfl|rfl|rfl
  · change short 7 9667 722181 + 2 * (short 9 2319 9667 + 2 * (short 9 1183 2319 +
      2 * (short 8 616 1183 + 2 * (short 0 25 616 + 2 * (short 0 5 25 + 2 * 0))))) ≤ _
    rw [zero 25 616 (by decide),zero 5 25 (by decide)]
    linarith only [root,first,second,owner16]
  · exact le.trans (bill32.trans (by norm_num))
  · exact le.trans (bill64.trans (by norm_num))

theorem reader_upper (sp : DrawSplit J) {k : Fin 3} (M : RootModel sp.N V k.succ)
    (card : #M.allRepPairs ≤ 2^40) (old : Upper k M.rootOldShortSlot) :
    pr (fun v => flagged M (sp.equiv v).1) ≤ (loss k.succ.val : ℝ) := by
  refine (flagged_bound sp M card).trans ((add_le_add (upper_sharp old) le_rfl).trans ?_)
  fin_cases k <;> norm_num [exponent,loss,deltaCap]

theorem reader_owner (sp : DrawSplit J) (M : RootModel sp.N V 0)
    (card : #M.allRepPairs ≤ 2^40) {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64)
    (old : Owner 722181 (profile u) M.rootOldShortSlot) :
    pr (fun v => flagged M (sp.equiv v).1) ≤ (loss 0 : ℝ) := by
  refine (flagged_bound sp M card).trans
    ((add_le_add (old.bound.trans (owner_sharp hu)) le_rfl).trans ?_)
  norm_num [loss,deltaCap]

#print axioms upper_sharp
#print axioms owner_sharp
#print axioms reader_upper
#print axioms reader_owner
end Uniform2752.Reuse.Mask.LogRows
end
