import Uniform2754RimArithmeticEndReducedPack
import Uniform2754RimArithmeticScaleTiny
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce
set_option maxHeartbeats 2000000

abbrev Pages := List (ℕ × ℕ)

def page (L : Data) (d : ℕ) := (pack false d radix L,pack true d radix L)

def check (L : Data) (pages : Pages) (start len : ℕ) :=
  (List.range len).all fun j =>
    let d := start+j
    decide (pages[d]?.getD (0,0) = page L d)

def Good (L : Data) (pages : Pages) (start len : ℕ) :=
  ∀ d : ℕ, start ≤ d → d < start+len → pages[d]?.getD (0,0) = page L d

theorem check_ok {L : Data} {pages : Pages} {start len : ℕ}
    (h : check L pages start len = true) : Good L pages start len := by
  intro d hl hu
  have e : pages[start+(d-start)]?.getD (0,0) = page L (start+(d-start)) :=
    of_decide_eq_true (List.all_eq_true.mp h (d-start) (List.mem_range.mpr (by omega)))
  rwa [Nat.add_sub_of_le hl] at e

theorem join {L : Data} {pages : Pages} (start a b : ℕ)
    (h : Good L pages start a) (k : Good L pages (start+a) b) :
    Good L pages start (a+b) := by
  intro d hl hu
  by_cases h' : d < start+a
  · exact h d hl h'
  · exact k d (by omega) (by omega)

structure Certified (L : Data) where
  pages : Pages
  bound : ∀ b, major b L < radix
  checked : Good L pages 0 35

def lookup (pages : Pages) (c h : ℕ) :=
  let z := pages[c+h]?.getD (0,0)
  read z.1 z.2 c h * 1020^(78-c-h)

theorem lookup_eq {L : Data} {cut : Cut} (cert : Certified L) (hs : sorted cut = L)
    (c h : ℕ) (hd : c+h ≤ 34) :
    lookup cert.pages c h = guards cut c h := by
  simp only [lookup,cert.checked _ (Nat.zero_le _) (show c+h < 0+35 by omega),page,
    read_eq c h L hd cert.bound,guards_eq_sieve]
  rw [←hs,sorted_eq]

#print axioms lookup_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce
