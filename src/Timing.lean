import Departure
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

attribute [local irreducible] edge Joint.read wire lowPos lastBit

theorem edgeChild (v : Path) (n : ℕ) (h : n+1 ≤44) :
    child (edge v n) = Joint.read v (n+1)%2049 := by
  rw [child,edge]
  change (2*(Joint.read v n%2049)+Joint.read v (n+1)%2)%2049 = _
  rw [←Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod,←readNext v n h]

theorem relative (v x : Path) (n : ℕ) :
    rel (edge v n) (edge x n) = ((Joint.read v n:ℤ)-Joint.read x n)%2049 := by
  rw [rel,edge,edge]
  change (((Joint.read v n % 2049:ℕ):ℤ)-((Joint.read x n % 2049:ℕ):ℤ))%2049=_
  omega

theorem tailStep (v : Path) (n j : ℕ) (h : n+j ≤ 44) :
    (Joint.read v (n+j):ℤ) = Joint.read v n * (2:ℤ)^j + ((Joint.read v (n+j)%2^j:ℕ):ℤ) := by
  have a := Nat.div_add_mod (Joint.read v (n+j)) (2^j)
  rw [quotient v h,Nat.mul_comm] at a
  exact_mod_cast a.symm

theorem toGap (v x : Path) (n j : ℕ) (h : n+j≤44) (δ : ℤ)
    (old : rel (edge v n) (edge x n)=δ%2049) :
    rel (edge v (n+j)) (edge x (n+j)) =
      (δ*2^j+((Joint.read v (n+j)%2^j:ℕ):ℤ)-((Joint.read x (n+j)%2^j:ℕ):ℤ))%2049 := by
  rw [relative] at old ⊢
  have key : (Joint.read v (n+j):ℤ)-Joint.read x (n+j) =
    ((Joint.read v n:ℤ)-Joint.read x n)*2^j +
    ((Joint.read v (n+j)%2^j:ℕ):ℤ)-((Joint.read x (n+j)%2^j:ℕ):ℤ) := by
    linear_combination tailStep v n j h - tailStep x n j h
  have mul : (((Joint.read v n:ℤ)-Joint.read x n)*2^j)%2049 = (δ*2^j)%2049 := by
    rw [Int.mul_emod,old,←Int.mul_emod]
  rw [key,Int.sub_emod,Int.add_emod,mul,←Int.add_emod,←Int.sub_emod]

theorem back (v x : Path) (n j : ℕ) (h : n+j<44) (δ : ℤ)
    (old : rel (edge v n) (edge x n)=δ%2049)
    (d : δ=1 ∨ δ= -1 ∨ δ=2 ∨ δ= -2)
    (a : (edge v (n+j)).1 ≠ (edge x (n+j)).1)
    (b : touch (edge v (n+j)) (edge x (n+j))) :
    9 ≤ j ∧ (δ=1 ∨ δ= -1 → 10 ≤ j) ∧
      (((2^j+2048)/2049:ℕ):ℚ)/(2*2^j) ≤
        (if δ=1 ∨ δ= -1 then 1 else 2)*(if 11 ≤ j then 1/4096 else 1/2048) := by
  have hit := (foreign a b).1
  rw [toGap v x n j h.le δ old] at hit
  let k := edge v (n+j)
  let t : Mark := ⟨j,k.1,k.2⟩
  have lim (p : Path) : 0 ≤ ((Joint.read p (n+j)%2^j:ℕ):ℤ) ∧
      ((Joint.read p (n+j)%2^j:ℕ):ℤ) < t.L := by
    constructor
    · exact Nat.cast_nonneg _
    · exact_mod_cast Nat.mod_lt _ (show 0 < (2:ℕ)^j by positivity)
  have u := returnRate t (by change j<44; omega) δ _ _ d (lim v) (lim x)
    (by simp only [t,Mark.L,Nat.cast_pow,Nat.cast_ofNat]; exact hit)
  simp only [t,Mark.rate,Mark.cap,Mark.L,Nat.cast_pow,Nat.cast_ofNat] at u
  exact u
#print axioms back
end
end Short2755.Primary.Trio.Track
