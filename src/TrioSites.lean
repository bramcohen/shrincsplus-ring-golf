import TrioWire
import TrioPattern
namespace Short2755.Primary.Trio.Joint
open Finset ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open RootPrice Rank
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
noncomputable section
theorem readNext (p : Path) (n : ℕ) (hn : n+1 ≤ 44) :
  read p (n+1) = 2 * read p n + read p (n+1)%2 := by
 have h := quotient p hn
 rw [pow_one] at h
 rw [←h,Nat.div_add_mod]
theorem parentIn (p : Path) (r : ℕ) (hr : r < 14)
  (start : ownerAt 16 (tag p 0) r = read p (offset r)%2049)
  (d : ℕ) (hd : d ≤ width 16 r) (ok : r < 13 ∨ d ≤ 2) :
  pos 16 (tag p 0) r d = read p (offset r + d)%2049 := by
 induction d with
 | zero => exact start
 | succ d ih =>
   change step 16 r d (pos 16 (tag p 0) r d) (Whole2049.bit (tag p 0) (code 16 r) d) =
    read p (offset r + d + 1)%2049
   have ex : ¬(r=13 ∧ d+1=width 16 r) := by
    rintro ⟨rfl,h⟩
    change d+1=3 at h
    omega
   have lim := offLe hr
   rw [nextOffset] at lim
   have e := readNext p (offset r+d) (by omega)
   rw [step,if_neg ex,ih (by omega) (by omega),wireBit p hr hd,←Nat.mod_add_mod,
    Nat.mul_mod_mod,Nat.mod_add_mod,←e]
theorem rootIn (p : Path) (r : ℕ) (hr : r < 14) :
  ownerAt 16 (tag p 0) r = read p (offset r)%2049 := by
 induction r with
 | zero =>
   rw [unpack p (by decide),chunk]
   change p.1.val%16 = (p.1.val%16*2^0+0)%2049
   omega
 | succ r ih =>
   rw [nextOffset]
   exact parentIn p r (by omega) (ih (by omega)) _ le_rfl (.inl (by omega))
theorem actual (p : Path) (r d : ℕ) (hr : r < 14) (hd : d < width 16 r) :
  pos 16 (tag p 0) r d = read p (offset r + d)%2049 := by
 apply parentIn p r hr (rootIn p r hr) d hd.le
 by_cases e : r=13
 · subst r; change d < 3 at hd; exact .inr (by omega)
 · exact .inl (by omega)
#print axioms actual
end
end Short2755.Primary.Trio.Joint
