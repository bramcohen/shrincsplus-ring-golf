import Uniform2754HighSourceOrderedEventOrdSourceBasis

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem total_eq {d t : ℕ} (hd : d+t ≤ 18) (k s c F : ℕ) :
    total d k s c F t = ∑ j ∈ range 19, coefficients d k s t j * (c^j * F^(18-j)) := by
  simp only [coefficients,sum_mul,total]
  rw [sum_comm (s := range 19)]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  exact (coeffAt_term (by omega) _ _ _ _).symm

theorem encode {d t : ℕ} (hd : d+t ≤ 18) (k s B : ℕ) :
    total d k s B 1 t = vector B 19 (coefficients d k s t) := by
  simp only [total_eq hd,one_pow,mul_one,vector]

def evaluate (B word c F : ℕ) :=
  ∑ j ∈ range 19, word / B^j % B * (c^j * F^(18-j))

theorem decode {d t k s B : ℕ} (hd : d+t ≤ 18)
    (hb : total d k s 1 1 t < B) (c F : ℕ) :
    evaluate B (total d k s B 1 t) c F = total d k s c F t := by
  rw [encode hd] at hb
  rw [evaluate,encode hd,total_eq hd]
  apply sum_congr rfl
  intro j hj
  rw [digit _ (mem_range.mp hj) hb]

#print axioms decode
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
