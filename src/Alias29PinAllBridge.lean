import Alias29PinAllMenu
import Alias29PartialCell
import Alias29ContactsDrawAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8100
section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status} {R : Ranks H}
def quote8 (g : H → Status) (R : Ranks H) :=
  ∑ k ∈ ledger8 g, (size8 R k:ℚ)*tagPrice g k
theorem endBound (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j)) (R : Ranks H) :
    (∑ a ∈ Fintype.piFinset S, finalMean w (p ∘ a) R) ≤ (∏ j, M j)*quote8 g R := by
  obtain ⟨A,ok,h⟩ := finalAverage hu hw old R
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ =>
    (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (old j))))
  refine (sum_le_sum (fun t ht => t.flatCap hu old (ok t ht))).trans ((compressed A ok).trans ?_)
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨t,h,rfl⟩ := mem_image.mp hk
    exact tagMem (ok t h)
  exact fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (tagNN g k)
def endQuote (g : H → Status) := avg (quote8 g)
theorem endMeanBound (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j)) :
    (∑ a ∈ Fintype.piFinset S, avg (finalMean w (p ∘ a))) ≤ (∏ j, M j)*endQuote g := by
  simp only [endQuote,avg,←sum_div,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun R _ => endBound hu hw old R
#print axioms endMeanBound
end

variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status} {R : Ranks H}
theorem suffixEnd {b : Fin 11} (hb : b.val ≤ 8) (d : Fin 4) (a : H → Path) :
    avg (later b d w a) ≤ avg (finalMean w a) := by
  apply avgMono
  intro r
  apply avgMono
  intro c
  apply avgMono
  intro x
  have h : beyond b d w a r c x → finalEight w a r x c := by
    intro v
    exact ⟨fun i => v.2.2.2.1 _ (by omega) (by omega),v.2.2.2.2⟩
  simp only [Masks.ind]
  split_ifs <;> try norm_num
  all_goals tauto
def endAmount (mark : Marks H) : Amount H :=
  fun z r => endQuote (fun j => (z j).after 8 (r j) (mark r j))
theorem endBridge (hu : Width u) (hw : (w.site 0).val < u)
    {n : ℕ} (d : Fin 4) (mark : Marks (Fin n)) :
    Bridge p key w 8 mark (suffixMean n 8 d w) (endAmount mark) := by
  intro S M g hp old r T N sub ne mt nx
  exact (sum_le_sum fun a _ => suffixEnd (b:=8) (by decide) d (p ∘ a)).trans
    (endMeanBound hu hw nx)
#print axioms endBridge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
