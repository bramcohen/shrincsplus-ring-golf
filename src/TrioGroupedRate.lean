import TrioGrouped
namespace Short2755.Primary.Trio.Joint
open Finset ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open RootPrice Rank
open _root_.Short2755.Primary.Grid.Join.Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def fee (j : ℕ) (δ : ℤ) : ℚ :=
  if j < 7 then 0 else if 11 ≤ j then 8/4096 else
    if j = 7 ∧ ¬(δ=1 ∨ δ= -1) then 16/2048 else 8/2048

theorem offsetEq (x : Path) (s y j : ℕ) (hj : j < 44) (δ e : ℤ)
    (start : ((s:ℤ)-read x (43-j))%2049 = δ%2049)
    (stop : ((read x 43:ℤ)-y)%2049 = e%2049) :
    (((s*2^j:ℕ):ℤ)-y)%2049 = (δ*2^j+e-((read x 43%2^j:ℕ):ℤ))%2049 := by
  have r := quotient x (show 43-j+j ≤ 44 by omega)
  rw [show 43-j+j=43 by omega] at r
  have a := Nat.div_add_mod (read x 43) (2^j)
  rw [r] at a
  have b : (2:ℤ)^j*read x (43-j)+((read x 43%2^j:ℕ):ℤ)=(read x 43:ℤ) := by exact_mod_cast a
  have mul : (((s:ℤ)-read x (43-j))*2^j)%2049 = (δ*2^j)%2049 := by
    rw [Int.mul_emod,start,←Int.mul_emod]
  have key : ((s*2^j:ℕ):ℤ)-y = ((s:ℤ)-read x (43-j))*2^j +
      ((read x 43:ℤ)-y) - ((read x 43%2^j:ℕ):ℤ) := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    linear_combination b
  rw [key,Int.sub_emod,Int.add_emod,mul,stop,← Int.add_emod,← Int.sub_emod]

theorem groupedRate (p : Pattern) (x : Path) (j y b : ℕ) (hl : p.rest = 2*2^j)
    (init : p.marks = [] → p.same = true)
    (hy : 0 < y ∧ y < 2048) (hj : j < 44) (δ e : ℤ)
    (hd : δ=1 ∨ δ= -1 ∨ δ=2 ∨ δ= -2) (he : -1 ≤ e ∧ e ≤ 1)
    (start : ((finish p.start p.marks:ℤ)-read x (43-j))%2049 = δ%2049)
    (stop : ((read x 43:ℤ)-y)%2049 = e%2049) :
    umean Path (fun v => if realizes v p ∧ terminal v y b then 1 else 0) ≤
      mass p * fee j δ := by
  have hv : 0 ≤ ((read x 43%2^j:ℕ):ℤ) ∧ ((read x 43%2^j:ℕ):ℤ) < (2:ℤ)^j := by
    constructor
    · positivity
    · exact_mod_cast Nat.mod_lt (read x 43) (show 0 < (2:ℕ)^j by positivity)
  have u := projectRate _ _ _ hy hj δ e _ hd he hv (offsetEq x _ _ _ hj δ e start stop)
  have nn : 0 ≤ mass p := by
    have a := countBound p
    have b : 0 ≤ ((allowed p).card:ℚ) := Nat.cast_nonneg _
    exact nonneg_of_mul_nonneg_right (b.trans a) (by norm_num)
  apply (grouped p _ y b hl init).trans
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left u nn

#print axioms groupedRate
end
end Short2755.Primary.Trio.Joint
