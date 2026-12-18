import Transfer
import Balance
namespace Placement.Trace
set_option maxHeartbeats 4000000

-- The packed prefix has d bits. Quotient and remainder append one bit.
def pos (s d i : ℕ) := (2^d*s+i)%2049
def reach (s d x : ℕ) := ∃ i < 2^d, pos s d i = x

theorem root (s i : ℕ) (h : i < 2^0) : pos s 0 i = s%2049 := by
  have hi : i = 0 := by simpa using h
  simp [pos,hi]

theorem descend (s d i : ℕ) (b : Fin 2) :
    pos s (d+1) (2*i+b.val) = (2*pos s d i + b.val)%2049 := by
  unfold pos
  rw [pow_succ,show 2^d*2*s+(2*i+b.val) = 2*(2^d*s+i)+b.val by ring]
  omega

theorem cull (s d x : ℕ) : reach s (d+1) x ↔
    ∃ y, reach s d y ∧ ∃ b : Fin 2, (2*y+b.val)%2049 = x := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [pow_succ] at hi
    refine ⟨pos s d (i/2),⟨i/2,by omega,rfl⟩,⟨i%2,by omega⟩,?_⟩
    rw [← descend]
    congr 1
    simp only
    omega
  · rintro ⟨y,⟨i,hi,rfl⟩,b,rfl⟩
    exact ⟨2*i+b.val,by rw [pow_succ]; omega,descend _ _ _ _⟩

theorem tree (s d i j : ℕ) (hd : d ≤ 11) (hi : i < 2^d) (hj : j < 2^d)
    (e : pos s d i = pos s d j) : i=j := by
  have h : 2^d ≤ 2^11 := Nat.pow_le_pow_right (by decide) hd
  exact interval _ i j (by omega) (by omega) e

theorem hole (s x : ℕ) (hx : x < 2049) :
    reach s 11 x ↔ x ≠ (2048*s+2048)%2049 := by
  change (∃ i < 2048, (2048*s+i)%2049 = x) ↔ _
  constructor
  · rintro ⟨i,hi,rfl⟩ he
    have := interval (2048*s) i 2048 (by omega) (by decide) he
    omega
  · intro h
    refine ⟨(x+s)%2049,by omega,by omega⟩

theorem full (s d x : ℕ) (hd : 12 ≤ d) (hx : x < 2049) : reach s d x := by
  have h : 2^12 ≤ 2^d := Nat.pow_le_pow_right (by decide) hd
  refine ⟨(x+2049-(2^d*s)%2049)%2049,by omega,?_⟩
  unfold pos
  omega

theorem contacts (s d i j : ℕ) : pos s d i = pos s d j ↔ i%2049=j%2049 := by
  unfold pos
  omega

theorem launch (U n a i : ℕ) (cfg : (U=16 ∧ n=128) ∨ (U=32 ∧ n=64))
    (ha : a < U) (hi : i < n) : pos 0 11 (a*n+i) = a*n+i := by
  simp only [pos,Nat.mul_zero,zero_add]
  rcases cfg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
#print axioms cull
#print axioms tree
#print axioms hole
#print axioms full
#print axioms contacts
#print axioms launch
-- Remove a seed-dependent coordinate shift before projecting to 512.
def normalize (s d x : ℕ) := (x+2049-(2^d*s)%2049)%2049
theorem recover (s d i : ℕ) : normalize s d (pos s d i) = pos 0 d i := by
  simp only [normalize,pos,Nat.mul_zero,zero_add]
  omega

def exit512 (x : ℕ) (b : Fin 2) := (2*x+b.val)%512
theorem exitInvariant (s d i : ℕ) (b : Fin 2) :
    exit512 (normalize s d (pos s d i)) b = exit512 (pos 0 d i) b := by
  rw [recover]

-- A raw projection does not commute with a ring rotation. Here
-- prefixes 0 and 256 have the same exit from seed 0 but not seed 256.
theorem rawExit :
    exit512 (pos 0 47 0) 0 = exit512 (pos 0 47 256) 0 ∧
    exit512 (pos 256 47 0) 0 ≠ exit512 (pos 256 47 256) 0 := by decide +kernel

-- Every protected subtree, regardless of where its root lies.
theorem separation (s d j t p q u v : ℕ) (fit : 2^j*t ≤ 2049)
    (hp : p < 2^j) (hq : q < 2^j) (hu : u < t) (hv : v < t)
    (e : ((2^d*s+p)*t+u)%2049 = ((2^d*s+q)*t+v)%2049) :
    p=q ∧ u=v := contiguous _ _ _ _ _ _ _ fit hp hq hu hv e

#print axioms exitInvariant
#print axioms rawExit
#print axioms separation
end Placement.Trace
