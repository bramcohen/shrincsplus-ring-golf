import Uniform2754IncompletePathDual
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

namespace Discount
variable {q : ℕ} (p : Tapes (Fin q))

def extra (q m : ℕ) (M C : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => (m-q*M (i+1))*C h + extra q m M C (i+1) h

theorem scaled (t : ℕ) (A E : Finset Site) (i h m w c : ℕ)
    (time : t+(i+1) ≤ 46) (cap : ∀ z, (hits A (i+1) z).card ≤ w)
    (last : ∀ a, counts (mark E) h (send p (t+i) a) ≤ c) :
    q * unpaid p t A E i (h+1) + rebate p E (t+i) (h+1) m ≤
      q * unpaid p t A E (i+1) h + rebate p E (t+(i+1)) h m +
        q*(q*(w*2^h) + (m-q*w)*c) := by
  have a := Nat.mul_le_mul_left q (cost p t A i time (counts (mark (univ \ E)) h) w cap)
  rw [Nat.mul_add,Finset.mul_sum (s:=univ)] at a
  simp only [←Nat.mul_assoc] at a
  have b := all p E (t+i) h m (q*w) c last
  rw [Nat.add_assoc t i 1,Nat.mul_assoc q w] at b
  unfold unpaid
  rw [Nat.mul_add q (q*(w*2^h))]
  simp only [counts] at a b ⊢
  omega

theorem ledger (t : ℕ) (A E : Finset Site) (i h m : ℕ) (M C : ℕ → ℕ)
    (time : t+(i+h) ≤ 46) (fin : E = known p (t+(i+h)))
    (cap : ∀ j, j ≤ i+h → ∀ z, (hits A j z).card ≤ M j)
    (last : ∀ j < h, ∀ z, counts (mark E) j z ≤ C j) :
    q * unpaid p t A E i h + rebate p E (t+i) h m ≤
      q*m + q*(q * fees M i h + extra q m M C i h) := by
  induction h generalizing i with
  | zero =>
    have no : unpaid p t A E i 0 = 0 := by
      apply sum_eq_zero
      intro d hd
      have k : seek i d ∈ E := fin.symm ▸ (mem_filter.mp hd).2
      simp [counts,mark,k]
    rw [no,fees,extra]
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero]
    refine le_trans (b:=∑ _ : Fin q, m) (sum_le_sum ?_) (by simp)
    intro a _
    simp only [counts,mark]
    split <;> simp
  | succ h ih =>
    have eq : i + 1 + h = i + h.succ := by omega
    have k := ih (i+1) (by omega) (by rw [eq];exact fin) (by rw [eq];exact cap)
      (fun j l => last j (by omega))
    have sc := scaled p t A E i h m (M (i+1)) (C h) (by omega) (cap _ (by omega))
      (fun a => last h (by omega) _)
    rw [fees,extra]
    simp only [Nat.mul_add] at k sc ⊢
    omega

#print axioms ledger
end Discount
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
