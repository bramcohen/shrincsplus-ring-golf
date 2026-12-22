import Uniform2754LightBroad

/-! UNTESTED. The broad quote reads the output flag only in its guard.
For an unseen ticket the two low tags need an active output. -/
namespace Uniform2754.LightMode

theorem broad_seen (u b e l R T L : Nat) (i out : Bool) (tag : Nat) :
    broadMatrixN u b e l R T L i true out tag =
      broadMatrixN u b e l R T L i true false tag := by
  simp [broadMatrixN, broadQuoteN]

theorem broad_low (u b e l R T L : Nat) (seen out : Bool) (tag : Nat) (lt : tag < 2) :
    broadMatrixN u b e l R T L true seen out tag = 0 := by
  have no2 : ¬ 2 = tag := by omega
  have no3 : ¬ 3 = tag := by omega
  simp [broadMatrixN, broadQuoteN, no2, no3]

theorem broad_ticket (u b e l R T L : Nat) (out : Bool) (tag : Nat) :
    broadMatrixN u b e l R T L false false out tag =
      if out = false ∧ tag < 2 then 0 else broadMatrixN u b e l R T L false true false tag := by
  cases out
  · by_cases low : tag < 2
    · have no2 : ¬ 2 = tag := by omega
      have no3 : ¬ 3 = tag := by omega
      simp [broadMatrixN, broadQuoteN, low, no2, no3]
    · have no0 : ¬ 0 = tag := by omega
      have no1 : ¬ 1 = tag := by omega
      simp [broadMatrixN, broadQuoteN, low, no0, no1]
  · simp [broadMatrixN, broadQuoteN]

#print axioms broad_seen
#print axioms broad_low
#print axioms broad_ticket
end Uniform2754.LightMode
