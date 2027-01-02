import Uniform2754PairedLowCompact
import ShrinkMaskCut2752
namespace Alias29.PairLite.Tape.P1.Compact
open FastRows
def simple (B : Rates) (f : Nat) : Gain := fun o t s =>
  let g := if o then 2 else if f≠0 ∨ t=2 then 1 else 0
  guarded B true g s 0 0 0
theorem simpleEq (B : Rates) (f a : Nat) :
    gain B true f a 0 0 = simple B f := by rfl
def trimmed (T : Data) (q b : Nat) (B : Rates) (f k d : Nat) :=
  let g := simple B (if f=2 then 1 else f)
  let i := decide (f=2)
  let m := nr k d
  let s := stride k d
  let cap := (T.broad k d i).1
  if q<k+d then sharing registered 16 b B true true f k 0 0 d 0 else
  if cap=0 then 0 else
  if cap * canon (k+d) (fun t => acc (flat g) ((t+1)*6)) < 2^s then
    let p := (T.broad k d i).2 * canon (k+d) (fun t => six (365+20*t) g (t+1))
    roundUp (field s p (m-1)) (unit b (k+d))
  else slabPay registered 16 b k d true i g 0
theorem trimmedEq (T : Data) (q b : Nat) (B : Rates) (f k d : Nat) :
    trimmed T q b B f k d = widePay T q b B f k d := by
  have canonVal {α : Type} (n : Nat) (g : Nat → α) : canon n g = g n := by cases n <;> rfl
  simp only [trimmed,widePay,canonVal,simpleEq]
def trimHigh (T : Data) (q b : Nat) (B : Rates) (f k d : Nat) :=
  let g := simple B (if f=2 then 1 else f)
  let i := decide (f=2)
  let m := nr k d
  let s := stride k d
  let cap := (T.high k d i).1
  if d<8 ∨ 6≤k ∨ q<k+d then peak (sharing registered 16 b B false true f k 0 0 d) d
  else if cap * canon (k+d) (fun t => acc (flat g) ((t+1)*6)) < 2^s then
    let p := (T.high k d i).2 * canon (k+d) (fun t => six (365+20*t) g (t+1))
    roundUp (field s p (m-1)) (unit b (k+d))
  else peak (sharing registered 16 b B false true f k 0 0 d) d
def trimStage (T : Data) (q D b : Nat) (B : Rates) := memo (fun w f k x y z =>
  if w then
    let n := q-k
    let R := 1+broadMass n 1 1
    bottom 2048 (fun d => (broadMass n R 0 / R^d % R) * trimmed T q b B f k d) n
  else if x<9 ∧ y<9 ∧ z<9 ∧ k+size x+size y+size z ≤ q then
    let n := q-k-size x
    let L := fun d => canon (clipped n d y) (fun r => lowPay T q D b B f k x r d)
    compose 16 b D n y z L (trimHigh T q b B f k)
  else price registered 16 b q D B f k x y z)
abbrev Ok (q m : Nat) (B : Rates) : Prop :=
  wideTest q B (MaskColumns.enormous B q) = true ∧
  test B (MaskColumns.offers m B) 0 9 = true ∧
  coherentCheck (MaskColumns.offers m B) = true
abbrev K (m : Nat) (B : Rates) (lo n : Nat)
    (h : MaskColumns.fitsSlice m B lo n = true := by decide +kernel) :
    MaskColumns.fitsSlice m B lo n = true := h
theorem M {m : Nat} {B : Rates} {lo a lo2 b c : Nat}
    (ha : MaskColumns.fitsSlice m B lo a = true)
    (hb : MaskColumns.fitsSlice m B lo2 b = true)
    (hlo : lo + a = lo2 := by rfl) (hc : a + b = c := by rfl) :
    MaskColumns.fitsSlice m B lo c = true :=
  hc ▸ MaskColumns.fits_merge ha (hlo ▸ hb)
abbrev mkRes (q m : Nat) (B : Rates) : Rates :=
  layer q B (MaskColumns.offers m B) (MaskColumns.enormous B q)
theorem ok_of (q m : Nat) (B : Rates)
    (hw : MaskColumns.fits (MaskColumns.wideDigit B) (3*(q+1)) = true := by decide +kernel)
    (hf : MaskColumns.fitsSlice m B 0 9 = true := by decide +kernel) : Ok q m B :=
  ⟨MaskColumns.wide_of_fits hw, MaskColumns.P hf, MaskColumns.coherent_of_all hf⟩
theorem ok_of_wide {q m : Nat} {B : Rates}
    (hw : wideTest q B (MaskColumns.enormous B q) = true)
    (hf : MaskColumns.fitsSlice m B 0 9 = true) : Ok q m B :=
  ⟨hw, MaskColumns.P hf, MaskColumns.coherent_of_all hf⟩
end Alias29.PairLite.Tape.P1.Compact
