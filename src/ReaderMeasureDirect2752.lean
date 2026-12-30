import ReaderMeasurePairing2752
import ReaderMeasureGrid2752
import ReaderMeasureContext2752

/-! Direct uniform source and spare words, ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf Alias29.Shortage
open Alias29.U2752.SignerLog (sub)
open Alias29.U2752.Coupled (dest fillFree)
open Uniform2754.Compiler (Raw)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.ReaderService (Desk SitePlan Lookup)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (Data)
open Short2755.Primary.RootGame.Alias29.External.Projection (DigTab)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 550
open Alias29.U2754.Images
open Short2755.Primary.RootGame.Alias29.External
attribute [local irreducible] unpackCoefficients

def spare (J : Type) [Fintype J] : Draw where
  I := J → Ans
  wt := (Block.finish (J → Ans)).wt
  pos := (Block.finish (J → Ans)).pos
  total := block_total (Block.finish (J → Ans))

def fullTree (D : Finset Query) (coin : Draw) (_ : RawTable × Unit) (_ : coin.I) :=
  Block.finish (D → Ans)

abbrev base (D : Finset Query) (coin : Draw) := start D coin (fullTree D coin)

structure Direct (D : Finset Query) (coin : Draw) (J V : Type) where
  data : (base D coin).I → Data sub.sizes V
  plan : (base D coin).I → SitePlan sub.sizes
  options : (base D coin).I → DigTab
  opening : (base D coin).I → Message → Lookup
  genuine : (a : (base D coin).I) → (j : Column) → (J → Ans) → Query → Ans
  tree : (base D coin).I → Raw sub.sizes Bool

namespace Direct
variable {D : Finset Query} {coin : Draw} {J V : Type} [Fintype J]
    (m : Direct D coin J V)

def common : Common (base D coin) V :=
  ⟨fun _ _ => spare J,m.data,m.plan,m.options,m.opening,m.genuine,m.tree⟩

abbrev book := m.common.book
abbrev Index := m.book.space.Fine

def words (i : m.Index) : (↥D ⊕ J) → Ans := Sum.elim i.1.2.2 i.2.2

def refill (i : m.Index) (x : (↥D ⊕ J) → Ans) : m.Index :=
  ⟨⟨i.1.1,i.1.2.1,fun d => x (.inl d)⟩,i.2.1,fun j => x (.inr j)⟩

theorem words_refill (i : m.Index) (x : (↥D ⊕ J) → Ans) :
    m.words (m.refill i x) = x := by
  funext a
  cases a <;> rfl

theorem refill_words (i : m.Index) : m.refill i (m.words i) = i := rfl

theorem refill_refill (i : m.Index) (x y : (↥D ⊕ J) → Ans) :
    m.refill (m.refill i x) y = m.refill i y := rfl

theorem price_refill (i : m.Index) (x : (↥D ⊕ J) → Ans) :
    m.book.space.price (m.refill i x) = m.book.space.price i := rfl

#print axioms words_refill
#print axioms refill_words
#print axioms refill_refill
#print axioms price_refill
end Direct
end
end Uniform2752.Reader.Prep.Measure
