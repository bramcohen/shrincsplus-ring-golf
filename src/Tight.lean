import Rates
namespace Short2755.Windows
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 100000
set_option linter.unusedSimpArgs false
def tightG : Row := { G with excess := 1351/100000/2^127 }
def tightH : Row := { H with excess := 1531/100000/2^127 }
def tightI : Row := { I with excess := 1643/100000/2^127 }
def tightJ : Row := { J with excess := 1909/100000/2^127 }
def tightK : Row := { K with excess := 2527/100000/2^127 }
def tightL : Row := { L with excess := 3879/100000/2^127 }
def tightM : Row := { M with excess := 6309/100000/2^127 }
def tightN : Row := { N with excess := 10370/100000/2^127 }
def tightO : Row := { O with excess := 15505/100000/2^127 }
def tightTable : List Row := [tightG, tightH, tightI, tightJ, tightK, tightL, tightM, tightN, tightO]
theorem tightCovered (q : Nat) (low : 761376 ≤ q) (high : q ≤ 2^127) :
  ∃ w ∈ tightTable, w.lo ≤ q ∧ q ≤ w.hi := by
 by_cases hG : q ≤ tightG.hi
 · refine ⟨tightG, by simp [tightTable], ?_, hG⟩
   simp only [tightG, tightH, tightI, tightJ, tightK, tightL, tightM, tightN, tightO, G,H,I,J,K,L,M,N,O] at *
   omega
 by_cases hH : q ≤ tightH.hi
 · refine ⟨tightH, by simp [tightTable], ?_, hH⟩
   simp only [tightG, tightH, tightI, tightJ, tightK, tightL, tightM, tightN, tightO, G,H,I,J,K,L,M,N,O] at *
   omega
 by_cases hI : q ≤ tightI.hi
 · refine ⟨tightI, by simp [tightTable], ?_, hI⟩
   simp only [tightG, tightH, tightI, tightJ, tightK, tightL, tightM, tightN, tightO, G,H,I,J,K,L,M,N,O] at *
   omega
 by_cases hJ : q ≤ tightJ.hi
 · refine ⟨tightJ, by simp [tightTable], ?_, hJ⟩
   simp only [tightG, tightH, tightI, tightJ, tightK, tightL, tightM, tightN, tightO, G,H,I,J,K,L,M,N,O] at *
   omega
 by_cases hK : q ≤ tightK.hi
 · refine ⟨tightK, by simp [tightTable], ?_, hK⟩
   simp only [tightG, tightH, tightI, tightJ, tightK, tightL, tightM, tightN, tightO, G,H,I,J,K,L,M,N,O] at *
   omega
 by_cases hL : q ≤ tightL.hi
 · refine ⟨tightL, by simp [tightTable], ?_, hL⟩
   simp only [tightG, tightH, tightI, tightJ, tightK, tightL, tightM, tightN, tightO, G,H,I,J,K,L,M,N,O] at *
   omega
 by_cases hM : q ≤ tightM.hi
 · refine ⟨tightM, by simp [tightTable], ?_, hM⟩
   simp only [tightG, tightH, tightI, tightJ, tightK, tightL, tightM, tightN, tightO, G,H,I,J,K,L,M,N,O] at *
   omega
 by_cases hN : q ≤ tightN.hi
 · refine ⟨tightN, by simp [tightTable], ?_, hN⟩
   simp only [tightG, tightH, tightI, tightJ, tightK, tightL, tightM, tightN, tightO, G,H,I,J,K,L,M,N,O] at *
   omega
 by_cases hO : q ≤ tightO.hi
 · refine ⟨tightO, by simp [tightTable], ?_, hO⟩
   simp only [tightG, tightH, tightI, tightJ, tightK, tightL, tightM, tightN, tightO, G,H,I,J,K,L,M,N,O] at *
   omega
 simp only [tightO,O] at hO
 omega
end Short2755.Windows
