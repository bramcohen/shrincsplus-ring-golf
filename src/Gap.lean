import Timing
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

theorem originRead (v : Path) : Joint.read v 0 = v.1.val%16 := by
  rw [Joint.read,wire,origin]
  rfl

theorem earlySmall (v : Path) {n : ℕ} (h : n<7) : Joint.read v n < 1024 := by
  have q := quotient v (show 0+n≤44 by omega)
  rw [zero_add,originRead] at q
  have a : Joint.read v n / 2^n < 16 := by omega
  have b := (Nat.div_lt_iff_lt_mul (by positivity)).mp a
  have e : (2:ℕ)^n ≤ 64 := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show n ≤ 6 by omega)
  omega

theorem quietTop (v x : Path) {n : ℕ} (h : n<7)
    (u : v.1.val%16 ≠ x.1.val%16) : ¬touch (edge v n) (edge x n) := by
  have av := earlySmall v h
  have ax := earlySmall x h
  intro c
  by_cases e : (edge v n).1 = (edge x n).1
  · have ev := quotient v (show 0+n≤44 by omega)
    have ex := quotient x (show 0+n≤44 by omega)
    rw [zero_add,originRead] at ev ex
    have a := congrArg Fin.val e
    rw [edge,edge] at a
    change Joint.read v n%2049 = Joint.read x n%2049 at a
    rw [show Joint.read v n = Joint.read x n by omega] at ev
    exact u (ev.symm.trans ex)
  · have a := (foreign e c).1
    rw [relative] at a
    omega

theorem shortEmpty (δ L x y : ℤ) (d : δ=1 ∨ δ= -1 ∨ δ=2 ∨ δ= -2)
    (h : L ≤ 256) (hx : 0≤x ∧ x<L) (hy : 0≤y ∧ y<L) :
    (δ*L+x-y)%2049≠0 ∧ (δ*L+x-y)%2049≠1024 ∧ (δ*L+x-y)%2049≠1025 := by
  rcases d with rfl|rfl|rfl|rfl <;> norm_num <;> omega

theorem gapQuiet (v x : Path) (n j : ℕ) (h : n+j≤44) (h8 : j≤8) (δ : ℤ)
    (old : rel (edge v n) (edge x n)=δ%2049)
    (d : δ=1 ∨ δ= -1 ∨ δ=2 ∨ δ= -2) :
    ¬touch (edge v (n+j)) (edge x (n+j)) := by
  have lim (p : Path) : 0 ≤ ((Joint.read p (n+j)%2^j:ℕ):ℤ) ∧
      ((Joint.read p (n+j)%2^j:ℕ):ℤ) < (2:ℤ)^j := by
    constructor
    · exact Nat.cast_nonneg _
    · exact_mod_cast Nat.mod_lt _ (show 0 < (2:ℕ)^j by positivity)
  have small : (2:ℤ)^j ≤ 256 := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℤ)) h8
  have a := shortEmpty δ _ _ _ d small (lim v) (lim x)
  rw [←toGap v x n j h δ old] at a
  intro c
  by_cases e : (edge v (n+j)).1 = (edge x (n+j)).1
  · apply a.1
    unfold rel
    rw [e,sub_self,Int.zero_emod]
  · exact (foreign e c).1.elim a.2.1 a.2.2

theorem afterDeparture (v x : Path) (n j : ℕ) (h : n+1+j≤44) (h8 : j≤8)
    (c : touch (edge v n) (edge x n))
    (neq : child (edge v n) ≠ child (edge x n)) :
    ¬touch (edge v (n+1+j)) (edge x (n+1+j)) := by
  let t := edge x n
  let a := edge v n
  have u : shift a t=side t%2049 ∨ shift a t=(2*side t)%2049 := by
    by_cases e : a.1=t.1
    · rcases shared a t e with k|k
      · exact (neq k.2.1).elim
      · exact .inl k.2.2
    have y := inverted a t e
    rcases c with k|k|k|k
    · exact (e k).elim
    · exact (neq k).elim
    · exact .inl (y.2.1 k).2.2
    · exact .inr (y.2.2 k).2.2
  have w : rel (edge v (n+1)) (edge x (n+1)) = shift a t := by
    unfold a t shift
    rw [relative,edgeChild _ _ (by omega),edgeChild _ _ (by omega)]
    omega
  have r := sideRange t
  rcases u with k|k
  · exact gapQuiet v x _ _ h h8 _ (w.trans k) (by omega)
  · exact gapQuiet v x _ _ h h8 _ (w.trans k) (by omega)
#print axioms quietTop
#print axioms afterDeparture
end
end Short2755.Primary.Trio.Track
