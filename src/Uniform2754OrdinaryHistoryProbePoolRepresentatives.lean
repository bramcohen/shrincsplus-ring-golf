import Uniform2754OrdinaryHistoryProbePoolModel
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance repsProbe : DecidableEq Probe := Classical.typeDecidableEq Probe

variable {w a : Path} {t n : ℕ}

theorem bitsCompile (h : bits w t n=bits a t n) (X : ℕ → Leaves) (U : Rim.Span) :
    Rim.compile w X t n U = Rim.compile a X t n U := by
  induction n generalizing t U with
  | zero => rfl
  | succ n ih =>
    rw [bits,bits,List.cons.injEq] at h
    simp only [Rim.compile,h.1,ih h.2]

theorem bitsLabels (L : List Rim.Label) (h : bits w t L.length=bits a t L.length) :
    labeled w t L=labeled a t L := by
  induction L generalizing t with
  | nil => rfl
  | cons p L ih =>
    rw [List.length_cons,bits,bits,List.cons.injEq] at h
    rw [labeled,labeled,h.1,ih h.2]

theorem bitsStack (h : bits w t n=bits a t n) :
    stack w t n=stack a t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [bits,bits,List.cons.injEq] at h
    have f : twoBits w t=twoBits a t := by funext z; simp only [twoBits,h.1]
    rw [stack,stack,ih h.2,tests,tests,twoWords,twoWords,f]

theorem stackNoGuard (w : Path) (t n : ℕ) (i : Fin 4) : Probe.last i ∉ stack w t n := by
  induction n generalizing t with
  | zero => simp [stack]
  | succ n ih => simp [stack,tests,ih]

#print axioms bitsStack
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
