import HeavyFirstDemand2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff

attribute [local irreducible] Finset.univ
set_option maxRecDepth 18000

namespace FirstSource
open Contacts.Sieve Contacts.Sieve.Large Contacts.Sieve.Small FirstCover
open Histories.MarkerTerms

-- Same length rule as worker 2's extendList and takeCount at 7ffe19d081.
def extend (r m R c : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | fuel+1, i =>
    let d := max 1 (R*26)
    if 8*i < c ∧ (r-m-i)*3*R * max d ((i+1)*1024) < 2048*(c-8*i)*d
    then extend r m R c fuel (i+1)
    else i

theorem extend_ok (r m R c fuel i : ℕ) (ok : i = 0 ∨ 8*(i-1) < c) :
    extend r m R c fuel i = 0 ∨ 8*(extend r m R c fuel i - 1) < c := by
  induction fuel generalizing i with
  | zero => exact ok
  | succ f ih =>
    simp only [extend]
    split
    · rename_i ht
      exact ih _ (.inr (by simpa using ht.1))
    exact ok

def length (q r : ℕ) (xs : List Arc) :=
  let c := demand q xs
  let fuel := q-xs.length
  if 8*fuel < c then fuel+1 else extend r xs.length (gaps xs.toFinset).card c fuel 0

theorem length_ok (q r : ℕ) (xs : List Arc) :
    length q r xs = 0 ∨ 8*(length q r xs - 1) < demand q xs := by
  simp only [length]
  split
  · rename_i h
    exact .inr (by simpa using h)
  exact extend_ok _ _ _ _ _ _ (.inl rfl)

#print axioms extend_ok
#print axioms length_ok
end FirstSource
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
