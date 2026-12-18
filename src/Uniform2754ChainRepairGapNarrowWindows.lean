import Uniform2754ChainRepairGapPoolGrid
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


namespace Forest.Walk
variable {i : Fin 63} {j : ℕ}

def inset (hj : j<26) (g : ℕ) (a : ℕ) (ha : a ≤ 9)
    (hg : 0<g) (len : g ≤ i.val+1) (fits : (g:ℤ)*size a ≤ 1024) : WindowPlan j i :=
  ⟨↑((i.val+1-g)/2),g,a,by omega,by omega,by omega,by omega,fits⟩

theorem reflect (hj : j<26) (g : ℕ) (a : ℕ) (ha : a ≤ 9)
    (hg : 0<g) (len : g ≤ i.val+1) (fits : (g:ℤ)*size a ≤ 1024) :
    (i.val+1:ℤ) - (inset hj g a ha hg len fits).offset - g = ↑((i.val+1-g+1)/2) := by
  simp only [inset]
  omega

def firstInset (hj : j<26) (h : 8 ≤ i.val+1) := inset hj 8 7 (by decide) (by decide) h (by decide)
def secondInset (hj : j<26) (h : 16 ≤ i.val+1) := inset hj 16 6 (by decide) (by decide) h (by decide)
def thirdInset (hj : j<26) (h : 32 ≤ i.val+1) := inset hj 32 5 (by decide) (by decide) h (by decide)
#print axioms reflect
end Forest.Walk
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

