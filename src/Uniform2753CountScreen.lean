import Uniform2753DigitCount
namespace Uniform2753.CountScreen
open Finset
structure Row where
 plain : ℕ
 width : ℕ
 cuts : ℕ
 target : ℕ
def layer : ℕ → Row
 | 0 => ⟨12, 54, 0, 436⟩
 | 1 => ⟨13, 43, 0, 396⟩
 | 2 => ⟨12, 54, 0, 434⟩
 | _ => ⟨13, 43, 1, 397⟩
namespace Row
variable (r : Row)
def front : Digits r.plain := fun i => if i.val < r.cuts then r.width - 1 else r.width
def back : Digits 9 := fun _ => r.width
def widths := Fin.append r.front r.back
abbrev Word := Digits (r.plain + 9)
def pairs := (r.plain + 1) / 2
def offset (i : ℕ) :=
 (if r.pairs = 6 then [0,2,3,5,1,4,0,2,4] else [0,2,4,5,1,3,0,3,6]).getD i 0
def delay (i : ℕ) := if i < 4 then 0 else if i < 6 then 2 else 3
def swap (i : ℕ) := if i = 5 ∨ i = 7 then 1 else 0
def schedule (i : Fin 9) (j : ℕ) :=
 let t := delay i
 if j < t then
  if t = 3 ∧ j = 0 then r.pairs + 2
  else r.pairs + (j - (t - 2) + swap i) % 2
 else (r.offset i + (j - t)) % r.pairs
def cap (p : ℕ) : Digits 9 := fun i =>
 let t := delay i
 if p < r.pairs then t + (p + r.pairs - r.offset i) % r.pairs + 1
 else if t = 0 then r.width
 else if p = r.pairs + 2 then if t = 2 then r.width else 1
 else t - 1 + (p - r.pairs + swap i) % 2
def rules := (List.range (r.pairs + 3)).map r.cap
def Valid (d : r.Word) := (∀ i, d i < r.widths i) ∧ (∑ i, d i) = r.target
def Covers (d : r.Word) := ∀ p < r.pairs + 3, Hits r.plain (r.cap p) d
def Screened (d : r.Word) := r.Valid d ∧ r.Covers d ∧ starts r.widths d ≤ 2
instance (d : r.Word) : Decidable (r.Screened d) := by
 unfold Screened Valid Covers
 infer_instance
def start (d : r.Word) (i : Fin (r.plain + 9)) := r.widths i - 1 - d i
end Row
end Uniform2753.CountScreen
