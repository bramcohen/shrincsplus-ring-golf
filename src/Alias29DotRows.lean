import Alias29DotLimit
namespace Alias29.Integer
open Finset Radix Convolve
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 70000
def weightedRow (a : Kernel) (v s r : ℕ) :=
  if r=0 then (∑ j, a j)*(v%B) else dot a (unpack B v) s r
theorem simpleRow {a d : Kernel} {v s p : ℕ} (hv : narrow v) (hs : s ≤ 6)
    (h : ∑ j, a j ≤ 2^140) (g : ∑ j, d j ≤ 2^140)
    (hz : s=0 → ∀ i, d i = 0) (hp : p*((∑ j, a j)+∑ j, d j) ≤ 2^216)
    (r : ℕ) (hr : r<65) :
    let y := p*lane (18-s+1) (reversed B a*B+reversed B d) (Integer.padded v)
    unpack B y r = p*(dot a (unpack B v) s (r+1)+dot d (unpack B v) (s-1) (r+1)) ∧
    unpack B y r ≤ 2^456 := by
  have e (i : ℕ) (hi : i<65) :
      unpack B (lane (18-s+1) (reversed B a*B+reversed B d) (Integer.padded v)) i =
      dot a (unpack B v) s (i+1) + dot d (unpack B v) (s-1) (i+1) := by
    by_cases u : s=0
    · have z : reversed B d = 0 := by simp [reversed,pack,hz u]
      rw [z,lanePlus a hv hs h i hi]
      simp [dot,hz u]
    exact pairDot a d v s i hv.1 hs (by omega) hi
      ((Nat.add_le_add (sizeLimit hv h) (sizeLimit hv g)).trans_lt (by decide +kernel))
  have lim (i : ℕ) : dot a (unpack B v) s i + dot d (unpack B v) (s-1) i ≤
      ((∑ j, a j)+∑ j, d j)*2^240 := by
    rw [add_mul]
    exact Nat.add_le_add (dotLimit a hv _ _) (dotLimit d hv _ _)
  obtain ⟨e1,e2⟩ := scaleLimit (f:=fun i => dot a (unpack B v) s i + dot d (unpack B v) (s-1) i) e lim hp r hr
  exact ⟨e1,e1.trans_le e2⟩
theorem doubleRow {a d : Kernel} {v w s p : ℕ} (hv : narrow v) (hw : narrow w)
    (hs : s ≤ 6) (hn : 0<s) (h : ∑ j, a j ≤ 2^140) (g : ∑ j, d j ≤ 2^140)
    (hp : p*((∑ j, a j)+∑ j, d j) ≤ 2^216) (r : ℕ) (hr : r<65) :
    let y := p*lane (18-s) (reversed B a) (Integer.padded v) +
      ceil p 2*lane (18-s+1) (reversed B d) (Integer.padded w)
    unpack B y r = p*dot a (unpack B v) s (r+1)+ceil p 2*dot d (unpack B w) (s-1) (r+1) ∧
    unpack B y r ≤ 2^457 := by
  have one := scaleLimit (f:=dot a (unpack B v) s)
    (fun i hi => readDot a v s i hv.1 hs hi ((sizeLimit hv h).trans_lt (by decide +kernel)))
    (dotLimit a hv s) ((Nat.mul_le_mul_left p (Nat.le_add_right _ _)).trans hp)
  have two := scaleLimit (f:=dot d (unpack B w) (s-1))
    (fun i hi => readDot d w (s-1) i hw.1 (by omega) hi ((sizeLimit hw g).trans_lt (by decide +kernel)))
    (dotLimit d hw (s-1)) ((Nat.mul_le_mul (ceilLe p 2 (by decide)) (Nat.le_add_left _ _)).trans hp)
  dsimp only
  rw [show 18-s+1=18-(s-1) by omega,addAt,(one r hr).1,(two r hr).1]
  · exact ⟨rfl,(Nat.add_le_add (one r hr).2 (two r hr).2).trans (by decide +kernel)⟩
  intro j hj
  have hj' := hj.trans_lt hr
  rw [(one j hj').1,(two j hj').1]
  exact (Nat.add_le_add (one j hj').2 (two j hj').2).trans_lt (by decide +kernel)
#print axioms simpleRow
#print axioms doubleRow
end Alias29.Integer
