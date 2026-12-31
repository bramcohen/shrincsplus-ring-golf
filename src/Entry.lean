import Balance
import Alt131
namespace Placement

-- Packed entry after removing one binary choice for U=16 and two for U=32.
theorem distinct (U n a b i j : ℕ) (cfg : (U = 16 ∧ n = 128) ∨ (U = 32 ∧ n = 64))
    (ha : a < U) (hb : b < U) (hi : i < n) (hj : j < n)
    (e : (a*n+i)%2049 = (b*n+j)%2049) : a=b ∧ i=j := by
  apply contiguous 0 U n a b i j _ ha hb hi hj
  · simpa only [zero_add] using e
  · rcases cfg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

-- Any position except 2048 can be reached by some entry.
theorem cover (U n x : ℕ) (cfg : (U = 16 ∧ n = 128) ∨ (U = 32 ∧ n = 64))
    (hx : x < 2048) : ∃ a < U, ∃ i < n, (a*n+i)%2049 = x := by
  refine ⟨x/n,?_,x%n,?_,?_⟩ <;>
    rcases cfg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

-- Consecutive entries protect a whole subtree until its packed descendants
-- no longer fit. Within-owner limits are 4 and 5, respectively.
theorem subtreeSafe (a n t p q i j : ℕ)
    (cfg : (n = 128 ∧ t ≤ 16) ∨ (n = 64 ∧ t ≤ 32) ∨ (n = 2 ∧ t ≤ 1024))
    (hp : p < n) (hq : q < n) (hi : i < t) (hj : j < t)
    (e : ((a+p)*t+i)%2049 = ((a+q)*t+j)%2049) : p=q ∧ i=j := by
  apply contiguous a n t p q i j _ hp hq hi hj e
  rcases cfg with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> omega

open Alt131
def build (u : ℕ) (a b : List ℕ) (added : ℕ) :=
  u - 2 + u*(tr9 a (2^a.length)+1) + u*2^a.length*tr9 b (2^b.length) +
    (2049*(293+added)+512*7)+512*146
def firstCode := [5,6,8,8]
def midCode := [8,8,6]
def wideCode := [21,21,21]
-- The swapped design moves 4-digit codes into the ring. Add the
-- difference in the sums of (cap+1) across the replaced blocks.
theorem counts :
    build 16 firstCode midCode 0 + 20480 = FS 16 ∧
    build 32 midCode midCode 0 + 73792 = FS 32 ∧
    build 16 firstCode wideCode 0 = FS 16 + 30208 ∧
    build 32 wideCode wideCode 0 + 16768 = FS 32 ∧
    build 16 firstCode midCode 3 + 14333 = FS 16 ∧
    build 32 midCode midCode 9 + 55351 = FS 32 := by decide +kernel
-- If the code boundaries stay put, reducing the seventh step early
-- cannot change the eighth residue. It can change the siblings at seven.
theorem early (p b : ℕ) : (2*(p%2049)+b)%2049 = (2*p+b)%2049 := by omega
#print axioms early
#print axioms distinct
#print axioms cover
#print axioms subtreeSafe
#print axioms counts
end Placement
-- probe orig003 1231
