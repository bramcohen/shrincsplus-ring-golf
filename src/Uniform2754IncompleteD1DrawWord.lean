import Uniform2754IncompleteD1SlotNorm
import Uniform2754IncompleteD1StripePair

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (Below)

def oldWord (w t n h o x : ℕ) :=
  if o = 0 then x else if o = 1 then slotScale w t n h x else pairScale w t n h x

def drawWord (w q n h a o x : ℕ) :=
  freshShift w (q+1) n a (oldWord w (q+1) n h o x)

theorem oldWordRead {w t n d b x : ℕ} (ht : 0 < t) (small : t ≤ 32)
    (pad : b+10 ≤ w) (src : Below w (2^b) x) (hd : d < n*t) (h o : ℕ) (ho : o ≤ 2) :
    digit w d (oldWord w t n h o x) =
      (d%t-h).descFactorial o * digit w d x := by
  rcases (by omega : o = 0 ∨ o = 1 ∨ o = 2) with rfl|rfl|rfl
  · simp [oldWord]
  · simpa [oldWord,hd] using (slotRead ht small (by omega) src n h).2 d
  simpa [oldWord,hd] using (pairRead ht small pad src n h).2 d

theorem drawRead {w q n d c b x : ℕ} (small : q ≤ 28) (pad : b+10 ≤ w)
    (src : Below w (2^b) x) (hd : d < n) (hc : c ≤ q)
    (h a o : ℕ) (ho : o ≤ 2) :
    digit w (d*(q+1)+c) (drawWord w q n h a o x) =
      if a ≤ c then (c-a-h).descFactorial o * digit w (d*(q+1)+(c-a)) x else 0 := by
  rw [drawWord,freshRead (by omega) hd (by omega)]
  split
  · have pos := Nat.mul_le_mul_right (q+1) (show d+1 ≤ n from hd)
    rw [Nat.succ_mul] at pos
    have fit : d*(q+1)+(c-a) < n*(q+1) := by omega
    have rem : (d*(q+1)+(c-a))%(q+1) = c-a := by
      rw [Nat.mul_comm d,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
    rw [oldWordRead (by omega) (by omega) pad src fit h o ho,rem]
  rfl

#print axioms drawRead
end Uniform2754.D1.Fresh
