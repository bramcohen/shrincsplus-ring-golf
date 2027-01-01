import Alias29Alphabet
import Mathlib.Tactic.Eval
import Uniform2754SmallBank
namespace Uniform2754.Small.Packed.Series
set_option maxRecDepth 12000
set_option maxHeartbeats 90000000 in
private def seedRows (s L words count : Nat) : List Nat := Id.run do
  let n := L^4
  let mut a : Array Nat := Array.replicate n 0
  for i in [:count] do
    let mut t := 0
    for j in [:4] do
      t := t + (1 + (words >>> (16*i+4*j)) % 16) * L^j
    let v := a[t]! + 1
    a := a.set! t v
  for j in [:4] do
    let e := L^j
    for p in [:n] do
      if p / e % L != 0 then
        let v := a[p]! + a[p-e]!
        a := a.set! p v
  let mut w := a.map Int.ofNat
  for j in [:4] do
    let e := L^j
    for p in [:n] do
      if p / e % L < L-1 then
        let v := w[p]! - w[p+e]!
        w := w.set! p v
  let mut sums : Array Int := Array.replicate 81 0
  for p in [:n] do
    if w[p]! != 0 then
      let q := fun (l r f : Nat) =>
        if f < 4 ∧ p / L^f % L < L-1 then 0
        else a[n-1-((n-1-p) / L^l % L^(r-l)) * L^l]!
      let b := fun (l r : Nat) => q l r r <<< (if r = 4 then l else 3+l-r)
      let mut x := b 0 4 <<< 256
      for j in [:4] do
        x := x + b 0 j
      let mut y := 0
      for i in [4-s:4] do
        y := y + 8*(q 0 0 i + q i (i+1) 4) + ((b (i+1) 4 / 2) <<< 256)
        for j in [i+1:4] do
          y := y + b (i+1) j / 2
      let mut u := w[p]!
      for k in [:9] do
        let mut v := u
        for m in [:9-k] do
          let z := sums[9*k+m]! + v
          sums := sums.set! (9*k+m) z
          v := v * Int.ofNat y
        u := u * Int.ofNat x
  let mut rows : List Nat := []
  for k in [:9] do
    let mut z := 0
    for m in [:9-k] do
      let v := (sums[9*k+m]!).toNat
      for i in [:k+m+1] do
        z := z + (((v >>> (256*i)) % (2^256)) <<< (192*(9*m+i)))
    rows := z :: rows
  return rows.reverse

private def table0 : List Nat := eval% (seedRows 0 9 _root_.Alias29.Alphabet.top 255)
private def table1 : List Nat := eval% (seedRows 1 8 _root_.Alias29.Alphabet.second 255)
private def table2 : List Nat := eval% (seedRows 2 8 _root_.Alias29.Alphabet.second 255)
private def table3 : List Nat := eval% (seedRows 3 8 _root_.Alias29.Alphabet.second 255)
private def table4 : List Nat := eval% (seedRows 4 10 _root_.Alias29.Alphabet.middle 1445)
private def table5 : List Nat := eval% (seedRows 5 9 _root_.Alias29.Alphabet.last 2025)
def data : ℕ → ℕ → ℕ
 | 0, 0 => eval% (table0.getD 0 0)
 | 0, 1 => eval% (table0.getD 1 0)
 | 0, 2 => eval% (table0.getD 2 0)
 | 0, 3 => eval% (table0.getD 3 0)
 | 0, 4 => eval% (table0.getD 4 0)
 | 0, 5 => eval% (table0.getD 5 0)
 | 0, 6 => eval% (table0.getD 6 0)
 | 0, 7 => eval% (table0.getD 7 0)
 | 0, 8 => eval% (table0.getD 8 0)
 | 1, 0 => eval% (table1.getD 0 0)
 | 1, 1 => eval% (table1.getD 1 0)
 | 1, 2 => eval% (table1.getD 2 0)
 | 1, 3 => eval% (table1.getD 3 0)
 | 1, 4 => eval% (table1.getD 4 0)
 | 1, 5 => eval% (table1.getD 5 0)
 | 1, 6 => eval% (table1.getD 6 0)
 | 1, 7 => eval% (table1.getD 7 0)
 | 1, 8 => eval% (table1.getD 8 0)
 | 2, 0 => eval% (table2.getD 0 0)
 | 2, 1 => eval% (table2.getD 1 0)
 | 2, 2 => eval% (table2.getD 2 0)
 | 2, 3 => eval% (table2.getD 3 0)
 | 2, 4 => eval% (table2.getD 4 0)
 | 2, 5 => eval% (table2.getD 5 0)
 | 2, 6 => eval% (table2.getD 6 0)
 | 2, 7 => eval% (table2.getD 7 0)
 | 2, 8 => eval% (table2.getD 8 0)
 | 3, 0 => eval% (table3.getD 0 0)
 | 3, 1 => eval% (table3.getD 1 0)
 | 3, 2 => eval% (table3.getD 2 0)
 | 3, 3 => eval% (table3.getD 3 0)
 | 3, 4 => eval% (table3.getD 4 0)
 | 3, 5 => eval% (table3.getD 5 0)
 | 3, 6 => eval% (table3.getD 6 0)
 | 3, 7 => eval% (table3.getD 7 0)
 | 3, 8 => eval% (table3.getD 8 0)
 | 4, 0 => eval% (table4.getD 0 0)
 | 4, 1 => eval% (table4.getD 1 0)
 | 4, 2 => eval% (table4.getD 2 0)
 | 4, 3 => eval% (table4.getD 3 0)
 | 4, 4 => eval% (table4.getD 4 0)
 | 4, 5 => eval% (table4.getD 5 0)
 | 4, 6 => eval% (table4.getD 6 0)
 | 4, 7 => eval% (table4.getD 7 0)
 | 4, 8 => eval% (table4.getD 8 0)
 | 5, 0 => eval% (table5.getD 0 0)
 | 5, 1 => eval% (table5.getD 1 0)
 | 5, 2 => eval% (table5.getD 2 0)
 | 5, 3 => eval% (table5.getD 3 0)
 | 5, 4 => eval% (table5.getD 4 0)
 | 5, 5 => eval% (table5.getD 5 0)
 | 5, 6 => eval% (table5.getD 6 0)
 | 5, 7 => eval% (table5.getD 7 0)
 | 5, 8 => eval% (table5.getD 8 0)
 | _, _ => 0
def low : Low := fun s k => base (data s k)
def lookup (a : ℕ → ℕ → ℕ) : Bank := fun u b => get (a (if 5 ≤ b then 16 else u) b)
def checks (n : ℕ) (v : Bank) (u start len : ℕ) :=
  (List.range len).all fun b => test low n v u (b+start)
theorem split {z : ℕ → ℕ → ℕ} {n u b : ℕ}
    (hu : u=16 ∨ u=32 ∨ u=64) (hb : b<11)
    (l : checks n (lookup z) 16 0 5 = true)
    (m : checks n (lookup z) 32 0 5 = true)
    (r : checks n (lookup z) 64 0 5 = true)
    (t : checks n (lookup z) 16 5 6 = true) :
    test low n (lookup z) u b = true := by
  simp only [checks,List.all_eq_true,List.mem_range,Nat.add_zero] at l m r t
  by_cases h : b<5
  · rcases hu with h'|h'|h' <;> subst u
    · exact l b h
    · exact m b h
    · exact r b h
  have e := t (b-5) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at e
  have h0 : b ≠ 0 := by omega
  have h1 : b ≠ 1 := by omega
  have h2 : ¬ b ≤ 2 := by omega
  have h3 : b ≠ 3 := by omega
  have h4 : b ≠ 4 := by omega
  have sk : skip u b = skip 16 b := by simp [skip,h0,h1]
  have sh : shape u b = shape 16 b := by simp only [shape,sk]
  have hst : hist low u b = hist low 16 b := by funext k m; simp only [hist,sk,sh]
  have dn : denominator u b = denominator 16 b := by funext k m; simp only [denominator,sh]
  simpa [test,num,den,lookup,h0,h1,h2,h3,h4,hst,dn,show 5 ≤ b by omega,show 5 ≤ b+1 by omega] using e
#print axioms split
end Uniform2754.Small.Packed.Series
