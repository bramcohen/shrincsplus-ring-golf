import Alias29ContactsCapacity
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
def bound (z n : ℕ) := (z / 65536^n)%4096
def jump (z n : ℕ) := (z / 65536^n /4096)%16
def verify (q z n : ℕ) :=
  let m := bound z n
  let h := jump z n
  if n=0 then q ≤ m else 0 < h ∧ h ≤ n ∧ h ≤ 11 ∧
    bound z (n-h)*min (m+1) (2^h) + q*work (m+1) h < (m+1)*2^h
instance (q z n : ℕ) : Decidable (verify q z n) := by
  unfold verify; dsimp;split <;> infer_instance
def valid (q z : ℕ) := ∀ j : Fin 46, verify q z j.val
instance (q z : ℕ) : Decidable (valid q z) := by unfold valid;infer_instance
variable {H : Type} [Fintype H] (p : Tapes H) {q z : ℕ}
theorem globalCap (hq : Fintype.card H ≤ q) (check : valid q z) (n : ℕ) (l : n ≤ 45) :
    (known p (46-n)).card ≤ bound z n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e : verify q z n := check ⟨n,by omega⟩
    unfold verify at e
    dsimp only at e
    split at e
    · subst n;exact (finalSize p).trans (hq.trans e)
    obtain ⟨a,b,c,d⟩ := e
    have old := ih (n-jump z n) (by omega) (by omega)
    rw [show 46-(n-jump z n)=46-n+jump z n by omega] at old
    exact shrink p hq c (by omega) old _ d
#print axioms globalCap
end Short2755.Primary.RootGame.Alias29.Contacts.Wave
