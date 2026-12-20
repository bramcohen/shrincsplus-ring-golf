import Uniform2754IncompleteTerminalEntryKey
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
namespace Terminal
open _root_.Uniform2754.IncompleteRows (Roots)
open _root_.Uniform2754.IncompleteEndFold (guardSeed billOf wordKernel payKernel)
variable {R : Roots} {a B : ℕ} {rho : ℕ → ℚ≥0} {bs : List Bool} {S U : Finset (Fin n)}

structure Ledger (n : ℕ) where
  first : Entry n
  centers : Finset (Fin n)
  last : Entry n

def blankEntry (n : ℕ) : Entry n :=
  ⟨fun _ => (.dark,0),([],fun _ => ⟨0,0,[]⟩),∅,∅,0⟩

def seedAt (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) :=
  guardSeed (billOf _root_.Uniform2754.IncompleteRows.fee) (p (44-B))

namespace Ledger
variable (c : Ledger n)

def left (B : ℕ) (S : Finset (Fin n)) :=
  if B = 36 then c.first.remaining S else S \ c.centers

def freshSet (B : ℕ) (S : Finset (Fin n)) := c.last.remaining (c.left B S)
def survivors := c.last.next c.centers

structure Valid (B : ℕ) (bs : List Bool) (S U : Finset (Fin n)) : Prop where
  one : B = 36 → c.first.valid 36 bs 36 true ∅ S U ∧ c.first.clean ∧
    c.centers = c.first.next ∅
  pay : B = 40 → c.first = blankEntry n ∧ c.centers ⊆ S
  two : c.last.valid B bs 40 false c.centers (c.left B S) U
  clean : c.last.clean

def total (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (S U : Finset (Fin n)) :=
  let fee := lastBill p (40-B) (seedAt p B) c.centers (c.left B S) U c.last
  if B = 36 then c.first.bill p 0 ∅ U fee else centerPrice (p 0) c.centers U * fee

theorem unique {c d : Ledger n} (hc : c.Valid B bs S U) (hd : d.Valid B bs S U)
    (eq : c.centers = d.centers) (f : c.first = d.first) (l : c.last.agrees d.last) : c = d := by
  have st := hd.two.state
  rw [←eq] at st
  have e := Entry.cleanEq hc.clean hd.clean l hc.two.state st
  cases c
  cases d
  simp_all only

#print axioms unique
end Ledger
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
