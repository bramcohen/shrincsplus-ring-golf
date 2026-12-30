import Uniform2752RetainedWords
import Uniform2752RetainedDated
import Uniform2752RetainedDonor
import Uniform2752RetainedConcrete
import Uniform2752LargeFirstExpanded
import Uniform2752InteriorBandActualBound

/-! Numerical inputs for selection on dates strictly between the first
mark and date 36. Counts specify prescribed sites, with the empty
prescription charged once for the whole menu. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
open Finset Contacts Contacts.Sieve Contacts.Sieve.Small.FirstBooks
open Uniform2752InteriorBandTariffCheck (TK)
noncomputable section
set_option autoImplicit false

def askY (e j : ℕ) (b : Bool) (s : ℕ) (i : Fin 8) : ℕ :=
  max 32 (max (dated e j b (s+9-i.val))
    (if i.val = 0 then 0 else dated e j b (s+10-i.val)))

def cellQuote (e j : ℕ) (b : Bool) (s : ℕ) (i : Fin 8) : ℚ :=
  (askY e j b s i : ℚ) / 65536

def alpha (e j : ℕ) (b : Bool) (s i : ℕ) : ℚ :=
  (donor e j b s i : ℚ) / 2^25

def spot (e j : ℕ) (b : Bool) (s : ℕ) : ℚ :=
  (dated e j b s : ℚ) / 65536

def fee (e j : ℕ) (b : Bool) (s : ℕ) : ℚ :=
  ((price e j b).price s : ℚ) / 2^88

def column (e j : ℕ) (b : Bool) (s : ℕ) (k : Later.Counts) : ℚ :=
  Later.charge TK.weight (FirstCover.Refresh.termList TK 29 Wave.cap29 Q29.u Q29.d s)
    (cellQuote e j b s) k

structure Selection (e j : ℕ) (b : Bool) (s : ℕ) : Prop where
  total : spot e j b s + spot e j b (s+1) + column e j b s 0 ≤ fee e j b s
  direct : spot e j b s ≤ fee e j b s * alpha e j b s 0
  other : spot e j b (s+1) ≤ fee e j b s * alpha e j b s 1
  marked : ∀ k : Later.Counts, 1 ≤ ∑ i, k i → (∑ i, k i) ≤ 4 →
    column e j b s k ≤ fee e j b s * Later.units (fun i => alpha e j b s (2+i.val)) k

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
