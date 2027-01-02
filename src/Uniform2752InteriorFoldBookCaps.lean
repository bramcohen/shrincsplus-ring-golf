import Mathlib.Tactic.Eval
import Uniform2752InteriorFoldCaps
import Uniform2754HighSourceOrbitFirstScreen

/-!
# The three-word caps `K` are caps

Sites §2, *From the words to a charge* (`docs/reduction/Uniform2754WorkerThreeEarlySites.md`):
for `p : Tapes (Fin q)` put `K_46 = q` and, for `1 ≤ s ≤ 45`,
`K_s = min(reach(z,s), U_s, D'_(s+1))`, the last term omitted at 45. This is `known(q)` of
`Uniform2754WorkerThreeEarlyWave.py`. Given `valid q z` and `Cyclic.Book q z u d`,
`(known p s).card ≤ K_s` (`bookCaps_caps`): use `finalSize` at 46, `globalCap` at `46 - s`,
the first conjunct of `Cyclic.covered` at `46 - s`, and its second conjunct at `45 - s`.

So the depth-eight coverage of `caseX`, `256 - W_K(t+10, 256)`, holds at `K = bookCaps`
(`coverageBook`), with `valid` and `Book` as its only inputs beyond the C4 hypotheses.
`Cyclic.witnessed` turns a Boolean check `good q z u d xs = true` into `Book q z u d`.
-/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- The three-word caps `K_s` of Sites §2 (`known(q)` in `EarlyWave.py`). -/
def bookCaps (q z u d : ℕ) (s : ℕ) : ℕ :=
  if s = 46 then q
  else if s = 45 then min (Cyclic.reach z 45) (Cyclic.reach u 45)
  else min (min (Cyclic.reach z s) (Cyclic.reach u s)) (Cyclic.reach d (s+1))

theorem bookCaps_caps {q z u d : ℕ} (p : Tapes (Fin q)) (v : valid q z)
    (book : Cyclic.Book q z u d) : Caps p (bookCaps q z u d) := by
  intro s lo hi
  have zc : s ≤ 45 → (known p s).card ≤ Cyclic.reach z s := by
    intro h45
    have g := globalCap p (Fintype.card_fin q).le v (46-s) (by omega)
    rw [show 46-(46-s) = s by omega] at g
    exact g
  have uc : s ≤ 45 → (known p s).card ≤ Cyclic.reach u s := by
    intro h45
    have c := (Cyclic.covered p v book (46-s) (by omega) (by omega)).1
    rw [show 46-(46-s) = s by omega] at c
    exact c
  have dc : s ≤ 44 → (known p s).card ≤ Cyclic.reach d (s+1) := by
    intro h44
    have c := (Cyclic.covered p v book (45-s) (by omega) (by omega)).2
    rw [show 46-(45-s)-1 = s by omega] at c
    unfold Cyclic.reach
    rw [show 46-(s+1) = 45-s by omega]
    exact c
  unfold bookCaps
  split
  · rename_i e
    subst e
    exact (finalSize p).trans (Fintype.card_fin q).le
  split
  · rename_i _ e
    subst e
    exact le_min (zc le_rfl) (uc le_rfl)
  rename_i n46 n45
  exact le_min (le_min (zc (by omega)) (uc (by omega))) (dc (by omega))

#print axioms bookCaps_caps
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave

namespace Short2755.Primary.RootGame.Alias29.Contacts.Cover
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Coverage `c_t ≥ 256 - W_K(t+10, 256)` at the three-word caps `K`. -/
theorem coverageBook {q z u d : ℕ} (p : Tapes (Fin q)) (w : Path) (uu : Fin q → ℕ → ℕ)
    (v : ℕ → ℕ) (t : ℕ) (ht : t ≤ 36) (ok : Valid p w uu v t) (un : Unres p w uu v t)
    (nD : ¬ Visited p t (siteD w t)) (nO : ¬ Visited p (t+1) (siteO w t))
    (f : FrameOf) (hf : f.site = outer w t) (vz : Wave.valid q z)
    (book : Wave.Cyclic.Book q z u d) :
    256 ≤ ((Ico (0 : ℤ) 256).filter fun x => f.blocked p (t+2) 8 x).card +
      Wave.windowK q (Wave.bookCaps q z u d) (36 - t) 256 :=
  coverageK p w uu v t ht ok un nD nO f hf (Fintype.card_fin q).le
    (Wave.bookCaps_caps p vz book)

#print axioms coverageBook
end
end Short2755.Primary.RootGame.Alias29.Contacts.Cover

namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic

private def hexVal (b : Nat) : Nat :=
  if 48 ≤ b ∧ b ≤ 57 then b - 48
  else if 97 ≤ b ∧ b ≤ 102 then b - 87
  else 0

def decW (s : String) : ℕ := Id.run do
  let bs := s.toUTF8
  let mut acc : ℕ := 0
  let mut i := 0
  while i < bs.size do
    let b := bs[i]!.toNat
    if b = 32 then
      i := i + 1
    else
      let mut cnt := 1
      let mut j := i
      let mut hasStar := false
      let mut num := 0
      while j < bs.size do
        let c := bs[j]!.toNat
        if c = 42 then
          hasStar := true
          break
        else if c = 32 then
          break
        else
          num := num * 10 + (c - 48)
          j := j + 1
      if hasStar then
        cnt := num
        i := j + 1
      let v := hexVal bs[i]!.toNat * 16 + hexVal bs[i + 1]!.toNat
      i := i + 2
      let mut r := 0
      while r < cnt do
        acc := acc * 65536 + v
        r := r + 1
  return acc

def decXs (s : String) : List (List ℕ × List ℕ) := Id.run do
  let bs := s.toUTF8
  let mut rows : Array (List ℕ × List ℕ) := #[]
  let mut i := 0
  while i < bs.size do
    let b := bs[i]!.toNat
    if b = 32 then
      i := i + 1
    else
      let mut cnt := 1
      let mut j := i
      let mut hasStar := false
      let mut num := 0
      while j < bs.size do
        let c := bs[j]!.toNat
        if c = 42 then
          hasStar := true
          break
        else if c = 32 ∨ c = 58 then
          break
        else
          num := num * 10 + (c - 48)
          j := j + 1
      if hasStar then
        cnt := num
        i := j + 1
      let mut hi := hexVal bs[i]!.toNat * 16 + hexVal bs[i + 1]!.toNat
      i := i + 3
      let mut vals : Array ℕ := #[]
      while i < bs.size do
        let c := bs[i]!.toNat
        if c = 32 then
          break
        vals := vals.push (hi * 16 + hexVal c)
        hi := hi - 1
        i := i + 1
      let row : List ℕ × List ℕ := ([], vals.toList)
      let mut r := 0
      while r < cnt do
        rows := rows.push row
        r := r + 1
  return rows.toList

end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
