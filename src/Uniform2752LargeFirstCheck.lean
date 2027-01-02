import Mathlib.Tactic.Eval
import Uniform2752LargeFirstWindow
import Uniform2752InteriorFoldBookCaps
import Alias29WaveNumbers

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open Finset
set_option autoImplicit false

def checkWindows (K C : ℕ → ℕ) (q : ℕ) : Bool :=
  (List.range 36).all fun j => [2,3,4,5,6].all fun h =>
    let r := min h (36-j)
    decide ((K (j+10+r) + q * (2^r - 1)) * 2^(h-r) ≤ C h)

theorem checked_windows {K C : ℕ → ℕ} {q : ℕ} (ok : checkWindows K C q = true)
    (j : ℕ) (hj : j < 36) : fitsWindow K C q j := by
  intro h hh
  obtain ⟨lo,hi⟩ := mem_Icc.mp hh
  have a := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
  have b : h ∈ [2,3,4,5,6] := by simp; omega
  exact of_decide_eq_true (List.all_eq_true.mp a h b)

#print axioms checked_windows

private def b90Val (c : Char) : ℕ :=
  let v := c.toNat
  if v < 45 then v - 35 else if v < 92 then v - 36 else v - 37

private def b90Nat (cs : List Char) : ℕ :=
  cs.foldl (fun a c => a * 90 + b90Val c) 0

private def base4Digs : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | fuel + 1, v, acc =>
    if v ≤ 1 then acc else base4Digs fuel (v / 4) ((v % 4) :: acc)

def decXs (s : String) : List (List ℕ × List ℕ) :=
  (s.splitOn " ").flatMap fun part =>
    match part.toList with
    | c :: z :: h1 :: h0 :: rest =>
      let h := b90Val h1 * 90 + b90Val h0
      let digs := List.replicate (b90Val z) 0 ++ base4Digs 40 (b90Nat rest) []
      let row := (digs.foldl (fun (p : ℕ × List ℕ) d =>
        let nxt := p.1 - (16 + d)
        (nxt, nxt :: p.2)) (h, [h])).2.reverse
      List.replicate (b90Val c) ([], row)
    | _ => []

end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
