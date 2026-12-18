import Uniform2754OutsideTripleHeterogeneous
import Uniform2754OutsideTripleRepairAlias
import Uniform2754OutsideTripleRepairHalf
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r x : Ticket}
  {i : Fin n} {W : Bucket n → ℚ} {Q : ℚ}

/-- The paid helper is omitted. The others may have different marker rates. -/
def ExceptRates (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ)
    (i : Fin n) (Q : ℚ) :=
  ∀ e ∈ tokens, ∃ p : Fin n → ℚ, (∀ j,0 ≤ p j) ∧ (∑ j,p j) ≤ Q/2048 ∧
    ∀ j, j ≠ i → Local k t r W j e (p j)

def Fixed (W : Bucket n → ℚ) (i : Fin n) (x : Ticket) :=
  ∀ a, a i ≠ x → W a = 0

theorem fillRate (nn : ∀ a, 0 ≤ W a) (pin : Fixed W i x)
    (rate : ExceptRates k t r W i Q) {e : Token} (tok : e ∈ tokens)
    (quiet : ¬ At k t r e x) :
    ∃ p : Fin n → ℚ, (∀ j,0 ≤ p j) ∧ (∑ j,p j) ≤ Q/2048 ∧
    ∀ j, Local k t r W j e (p j) := by
  obtain ⟨p,pos,budget,other⟩ := rate e tok
  refine ⟨p,pos,budget,fun j => ?_⟩
  by_cases eq : j=i
  · subst j
    intro a
    refine le_trans ?_ (mul_nonneg (pos i) (sum_nonneg fun _ _ => nn _))
    apply sum_nonpos
    intro y _
    split
    · rename_i h
      exact (pin _ (by rw [update_self]; intro eq; exact quiet (eq ▸ h))).le
    exact le_rfl
  exact other j eq

theorem raiseExcept (rate : ExceptRates k t r W i Q) (le : Q ≤ 30) :
    ExceptRates k t r W i 30 := by
  intro e he
  obtain ⟨p,pos,budget,other⟩ := rate e he
  exact ⟨p,pos,budget.trans (div_le_div_of_nonneg_right le (by norm_num)),other⟩

theorem emptyHistory (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) :
    mass W (realizes k t r []) = ∑ a,W a := by simp [mass,realizes]

theorem pinNear (nn : ∀ a, 0 ≤ W a) (pin : Fixed W i x)
    (rate : ExceptRates k t r W i 30) (paid : ClassAt k t r true x)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 24274/1000000 * ∑ a,W a := by
  let P : Band k t r W 0 12 := localHalf nn (fun _ he _ l h hit =>
    fillRate nn pin rate he (silent paid he l h hit))
  rw [←emptyHistory k t r W]
  exact near nn P ht hn

theorem pinFar (nn : ∀ a, 0 ≤ W a) (pin : Fixed W i x)
    (rate : ExceptRates k t r W i 30) (paid : ClassAt k t r false x)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 1144/1000000 * ∑ a,W a := by
  obtain ⟨d,hd,unaffected⟩ := farSkip paid
  let P : Drop k t r W d := localDrop nn (fun e he b l h hit =>
    fillRate nn pin rate he (unaffected e he b l h hit))
  rw [←emptyHistory k t r W]
  exact far nn P hd ht hn

#print axioms pinNear
#print axioms pinFar
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
