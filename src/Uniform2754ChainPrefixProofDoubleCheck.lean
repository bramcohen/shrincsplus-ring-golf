import Uniform2754ChainPrefixProofDouble
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Double
set_option maxHeartbeats 800000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 500000
theorem set0 : ∀ a : Fin 5, ∀ i flag neg, good (0+a.val) i flag neg := by decide +kernel
theorem set1 : ∀ a : Fin 5, ∀ i flag neg, good (5+a.val) i flag neg := by decide +kernel
theorem set2 : ∀ a : Fin 5, ∀ i flag neg, good (10+a.val) i flag neg := by decide +kernel
theorem set3 : ∀ a : Fin 5, ∀ i flag neg, good (15+a.val) i flag neg := by decide +kernel
theorem set4 : ∀ a : Fin 5, ∀ i flag neg, good (20+a.val) i flag neg := by decide +kernel
theorem set5 : ∀ a : Fin 4, ∀ i flag neg, good (25+a.val) i flag neg := by decide +kernel
theorem checked : ∀ e : Fin 29, ∀ i flag neg, good e.val i flag neg := by
  intro e
  by_cases h0 : e.val < 5
  · have r : e.val = 0 + (e.val-0) := by omega
    rw [r]
    exact set0 ⟨e.val-0,by omega⟩
  by_cases h1 : e.val < 10
  · have r : e.val = 5 + (e.val-5) := by omega
    rw [r]
    exact set1 ⟨e.val-5,by omega⟩
  by_cases h2 : e.val < 15
  · have r : e.val = 10 + (e.val-10) := by omega
    rw [r]
    exact set2 ⟨e.val-10,by omega⟩
  by_cases h3 : e.val < 20
  · have r : e.val = 15 + (e.val-15) := by omega
    rw [r]
    exact set3 ⟨e.val-15,by omega⟩
  by_cases h4 : e.val < 25
  · have r : e.val = 20 + (e.val-20) := by omega
    rw [r]
    exact set4 ⟨e.val-20,by omega⟩
  have r : e.val = 25 + (e.val-25) := by omega
  rw [r]
  exact set5 ⟨e.val-25,by omega⟩
#print axioms checked
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Double
