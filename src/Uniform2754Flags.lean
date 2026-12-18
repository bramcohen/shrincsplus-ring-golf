import Alias29Eligible
import Uniform2754Recover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Early
open Contacts Paths _root_.Alias29
set_option maxHeartbeats 2500000
-- Request the hit discount even on the last step, when no new flag is stored.
def request (q : ℕ) (s : Count) := action q 8 s
theorem valid (q : ℕ) (s : Count) : validTag s.k (request q s) := actionValid q 8 s
theorem carry {q b t i : ℕ} {s : Count} (h : request q s t i = true) :
    earlyTag b s.k t i = decide (b < 10) := by
  simp only [request,action,decide_eq_true_eq] at h
  simp [earlyTag,h.2.1,h.2.2.1,h.2.2.2.1]
def allowed (b : ℕ) (s : Count) :=
  s.k+s.x+s.y+s.z < 11 ∧ (b=0 → s.x=0) ∧ (b≤1 → s.y=0) ∧ (b≤2 → s.z=0)
theorem includes {b : ℕ} {s : Count} (e : eligible b s) : allowed b s :=
  ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1⟩
theorem advance {q b t i v : ℕ} {s : Count} (h : soundCount q s) (e : allowed b s)
    (ht : t+s.x ≤ q) (hl : t+s.x+min s.y (q-t-s.x)<11) (hi : i ≤ t)
    (hv : v=0 ∨ (v=1 ∧ i<t)) :
    allowed (b+1) (s.next q t i v) ∧ soundCount q (s.next q t i v) := by
  unfold soundCount at *
  unfold allowed at *
  simp only [Count.next]
  omega
def safe (q j : ℕ) (F : ℕ → ℕ) :=
  let n := min q 10
  ∀ z ≤ (if 3≤j then n else 0), ∀ y ≤ (if 2≤j then n-z else 0),
  ∀ x ≤ n-z-y, ∀ k ≤ n-z-y-x,
  ∀ tx ≤ min 1 x, ∀ ty ≤ min 1 y, ∀ tz ≤ min 1 z,
    Integer.fitsWord (F (Integer.tagKey k x y z tx ty tz))
theorem word {q j : ℕ} {z : Count} {F : ℕ → ℕ}
    (h : soundCount q z) (e : allowed j z) (f : safe q j F) :
    Integer.fitsWord (F z.loc) := by
  unfold soundCount at h
  unfold allowed at e
  rw [Count.loc]
  exact f z.z (by split <;> omega) z.y (by split <;> omega) z.x (by omega)
    z.k (by omega) z.tx (by omega) z.ty (by omega) z.tz (by omega)
#print axioms advance
#print axioms word
end Short2755.Primary.RootGame.Alias29.Reentry.Early
