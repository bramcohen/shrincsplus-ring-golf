import Uniform2754ChainLateProofDpDirectGrid
import Alias29Rescale
namespace Uniform2754.DirectKernel
open Finset Alias29.Radix

/-- The low q bits of every period of length L*q are the answers,
after the first L−1 lanes have been removed. -/
def answers (q L G x : ℕ) : ℕ :=
  (x >>> (q*(L-1))) &&& mask (q*L) G (q*L-q)

theorem answersAt (q L G x g : ℕ) (hl : 0 < L) (hg : g < G) :
    slice (q*L) g (answers q L G x) = slice q (g*L+(L-1)) x := by
  have length : q ≤ q*L := Nat.le_mul_of_pos_right _ hl
  have m := maskEntry (q*L) G (q*L-q) g hg
  rw [show q*L-(q*L-q)=q by omega, field, ← pow_mul, ← Nat.shiftRight_eq_div_pow] at m
  rw [slice, answers, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_and_distrib, Nat.and_mod_two_pow, m, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 length), ← Nat.shiftRight_add,
    show q*(L-1)+q*L*g = q*(g*L+(L-1)) by ring, slice, Nat.and_two_pow_sub_one_eq_mod]



def repeatWord (s x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let h := (n+1)/2
    let w := repeatWord s x h
    let both := w + (w <<< (s*h))
    if (n+1)%2=0 then both else both + (x <<< (s*(h+h)))
termination_by n => n
decreasing_by omega

theorem repeatWord_eq (s x n : ℕ) :
    repeatWord s x n = encode (2^s) n (fun _ => x) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [repeatWord, encode]
    | succ n =>
      let h := (n+1)/2
      have hh : h < n+1 := by unfold h; omega
      have join : encode (2^s) (h+h) (fun _ => x) =
          repeatWord s x h + (repeatWord s x h <<< (s*h)) := by
        rw [ih h hh, Nat.shiftLeft_eq, pow_mul]
        unfold encode
        rw [sum_range_add, sum_mul]
        refine congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
        rw [pow_add, mul_assoc, Nat.mul_comm ((2^s)^h)]
      rw [repeatWord]
      change (if (n+1)%2=0 then repeatWord s x h + (repeatWord s x h <<< (s*h))
        else repeatWord s x h + (repeatWord s x h <<< (s*h)) + (x <<< (s*(h+h)))) = _
      rw [←join]
      split
      · rw [show h+h=n+1 by unfold h; omega]
      · rw [Nat.shiftLeft_eq, pow_mul, show h+h=n by unfold h; omega]
        exact (sum_range_succ (fun j => x*(2^s)^j) n).symm

def grab (q L G x : ℕ) :=
  (x >>> (q*(L-1))) &&& repeatWord (q*L) (2^q-1) G

theorem grab_eq (q L G x : ℕ) (hl : 0 < L) :
    grab q L G x = answers q L G x := by
  have bound : q ≤ q*L := Nat.le_mul_of_pos_right _ hl
  rw [grab, answers, mask, repeatWord_eq, show q*L-(q*L-q)=q by omega]


/-- A single masked equality checks all splits and all successor groups. -/
theorem gridRead {G L M : ℕ} (bits : ℕ) (v : Fin G → Fin L → ℕ) (a : Fin M → Fin L → ℕ)
    {cap : ℕ} (hv : ∀ g i, v g i ≤ cap)
    (room : cap * (∑ e, ∑ j, a e j) < 2^bits)
    {z : ℕ} (ok : grab bits L (M*G) (bundle (2^bits) v * gridRates (2^bits) G a) = z)
    (e : Fin M) (g : Fin G) (hl : 0 < L) :
    slice (bits*L) (e.val*G+g.val) z = ∑ j, v g j * a e j := by
  have h := Nat.mul_le_mul_right G e.isLt
  rw [Nat.succ_mul] at h
  rw [← ok, grab_eq _ _ _ _ hl, answersAt _ _ _ _ _ hl (by omega)]
  exact gridDigit bits v a hv room e g

theorem gridRoom (b : ℕ) {s : ℕ}
    (h : s ≤ 2^(if b = 0 then 350 else 204)) :
    2^288 * s < 2^(if b = 0 then 640 else 512) := by
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ h) ?_
  split <;> decide +kernel

#print axioms gridRead
#print axioms gridRoom
end Uniform2754.DirectKernel
