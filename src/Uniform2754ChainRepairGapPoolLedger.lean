import Uniform2754ChainRepairGapPoolCells
import Uniform2754ChainRepairGapClipQuoted
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Direct
def sharedInvoice (k : Fin 3) (n q : ℕ) :=
  ∃ V : ℕ → ℚ, (∀ j,j < 26 → lengthLine k n j (V j) ∨ pooledLine k n j (V j)) ∧
    (∑ j : Fin 44,if j.val<26 then V j.val else 0) ≤ (q:ℚ)/2^20

theorem sharedInvoice.paid (lo : 29 ≤ n) (hi : n ≤ 73) {q : ℕ}
    (h : sharedInvoice k n q) : shortBill k n ≤ fullPrice k n + (q:ℚ)/2^20 := by
  obtain ⟨V,e,h⟩ := h
  refine le_trans ?_ (add_le_add_right h _)
  rw [fullPrice,←sum_add_distrib,shortBill]
  refine sum_le_sum fun j _ => ?_
  by_cases y : j.val<26
  · simp only [if_pos y,body,mul_add]
    rw [add_right_comm]
    rcases e _ y with t|t <;> exact add_le_add_right (t.bound lo hi) _
  simp only [if_neg y,add_zero,le_refl]

theorem sharedCharge (G : Fin 3 → ℕ → ℕ) (slip : Fin 3 → ℕ → ℚ)
    (gap : ∀ k n,29 ≤ n → n ≤ 73 → Active k n → sharedInvoice k n (G k n))
    (complete : ∀ k n,29 ≤ n → n ≤ 73 → Active k n →
      fullPrice k n ≤ (RepairTotal.fixed k n:ℚ)/2^20 + slip k (n-1))
    (late : ∀ k e, AtEndpoint k e → EndpointQuote k e)
    (enough : (∑ k : Fin 3,∑ i ∈ range 98,if Active k (i+1) then slip k i else 0)
      ≤ reserve) :
    largeBill (during deepRate) ≤
      (((1582594199 + RepairTotal.ticks G : ℕ):ℚ)/2^20 + reserve)/10^6 := by
  refine RepairTotal.revised G slip ?_ late enough
  intro k i hi a
  have m := activeRange k ⟨i,hi⟩ a
  refine (activeLine k i hi a).trans (((gap k _ a.1 m a).paid a.1 m).trans ?_)
  rw [RepairTotal.earlyPrice,Nat.cast_add,add_div,add_right_comm _ _ (slip k i)]
  exact add_le_add_left (complete k _ a.1 m a) _
theorem sharedQuote (slip : Fin 3 → ℕ → ℚ)
    (gap : ∀ k n,29 ≤ n → n ≤ 73 → Active k n → sharedInvoice k n (RepairTotal.Restored.plan k n))
    (complete : ∀ k n,29 ≤ n → n ≤ 73 → Active k n →
      fullPrice k n ≤ (RepairTotal.fixed k n:ℚ)/2^20 + slip k (n-1))
    (late : ∀ k e, AtEndpoint k e → EndpointQuote k e)
    (enough : (∑ k : Fin 3,∑ i ∈ range 98,if Active k (i+1) then slip k i else 0)
      ≤ reserve) :
    largeBill (during deepRate) ≤ (1968099845/10^6:ℚ)/10^6 :=
  (sharedCharge RepairTotal.Restored.plan slip gap complete late enough).trans RepairTotal.Restored.priced
#print axioms sharedQuote
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

