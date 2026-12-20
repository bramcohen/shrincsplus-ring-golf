import Uniform2754HighSourceOrderedEventOrdSourcePremium

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem commute_paid (d i : Fin 4) (x : Res) :
    paid i (paid d x) = paid d (paid i x) := by
  funext j
  unfold paid
  split_ifs <;> rfl

theorem Complementary.pay {f : Value} (h : Complementary f) (i : Fin 4) :
    Complementary (fun x n => f (paid i x) n) := by
  intro d e he x n
  dsimp only
  rw [commute_paid d i,commute_paid d i,commute_paid e i]
  exact h d e he (paid i x) n

theorem Complementary.add {f g : Value} (hf : Complementary f) (hg : Complementary g) :
    Complementary (fun x n => f x n + g x n) := by
  intro d e he x n
  dsimp only
  rw [add_sub_add_comm,add_sub_add_comm]
  exact add_le_add (hf d e he x n) (hg d e he x n)

theorem Complementary.scale {f : Value} (h : Complementary f) {a : ℚ} (ha : 0 ≤ a) :
    Complementary (fun x n => a * f x n) := by
  intro d e he x n
  dsimp only
  rw [← mul_sub,← mul_sub]
  exact mul_le_mul_of_nonneg_left (h d e he x n) ha

#print axioms Complementary.pay
#print axioms Complementary.add
#print axioms Complementary.scale
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
