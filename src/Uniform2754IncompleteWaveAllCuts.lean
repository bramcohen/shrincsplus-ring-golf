import Uniform2754IncompleteWavePaid
import Uniform2754IncompleteTerminalFixed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
open _root_.Uniform2754.IncompleteLaw (spec28 spec32)
open _root_.Uniform2754.IncompleteRows (Row Route)

structure CutChecks (A : Row t) : Prop where
  mono : ∀ r, Monotone (A.roots.up r)
  wave : Checks A.roots
  terminal : Differences A.roots
  price : Enough A.rho
  seed : SeedChecks
  mid : Matches spec28 midCode
  last : Matches spec32 lastCode

theorem CutChecks.pays (A : Row t) (h : CutChecks A) (ht : t ≤ 28)
    (k : Fin 3) (n B : ℕ) : PaysCut A k n B := by
  intro route lo hi
  by_cases early : B = 28 ∨ B = 32
  · exact paysWave A early hi h.mono h.wave h.terminal.rates h.seed h.mid h.last route lo hi
  have branch : B = 36 ∨ B = 40 ∨ B = 44 := by
    have mem : B ∈ [28,32,36,40,44] := route.1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    omega
  exact paysOfFixed A (fixedTerminal A k branch route ht hi h.terminal h.last h.price) route lo hi

#print axioms CutChecks.pays
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
