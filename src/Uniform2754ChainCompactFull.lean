import Uniform2754ChainDetailedRates
import Uniform2754ChainCompactEndRows
import Uniform2754SmallCertified
namespace Uniform2754.ChainCompact.Full
open Uniform2754.Small Short2755.Primary.RootGame.Alias29.Lanes
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option exponentiation.threshold 100000

abbrev Blob := ℕ → ℕ → ℕ → ℕ → ℕ
def N (u b : ℕ) := Packed.alphabet (Packed.shape u b)
def D (u b k m : ℕ) := 2048*N u b*(16*N u b)^k*(32768*N u b)^m
def A (u b k : ℕ) := 4 * End.F * D u b k 4 * 100^27

theorem A_pos (u b k : ℕ) : 0 < A u b k := by
  have hn : 0 < N u b := by unfold N Packed.alphabet; split_ifs <;> decide
  unfold A D End.F
  positivity

def rad (q u b k m : ℕ) := Packed.raw (Packed.hist Packed.Series.low u b)
  (Packed.denominator u b) (Packed.Series.bank q u (b+1)) k m

def fee (q u b k m e : ℕ) :=
  4 * End.F * D u b k 4 * rad q u b k m * 111^e * 100^(27-e)

def detailed (q b : ℕ) (s : Mix.State) (t l : ℕ) :=
  s.k+(t+l) ≤ 8 ∧ t+l ≤ 4 ∧ s.k+s.x+s.y+s.h+t ≤ Page.cap q ∧ (b≠0 ∨ t=0)

instance (q b : ℕ) (s : Mix.State) (t l : ℕ) : Decidable (detailed q b s t l) := by
  unfold detailed; infer_instance

def pay (o : Mix.Outcome) (m i : ℕ) (v : ℕ → ℕ) :=
  let e : Cell.Entry := ⟨m,1,o.raw,0,0⟩
  if i=0 then Cell.mass e * v 0 else
  Cell.fixed e * v 0 + End.sumN 11 (fun j => Cell.coeff e j * v (nextLane i j m))

def role (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (i t l r : ℕ) (high : Bool) :=
  let m := t+l
  let os := End.cells (s.k+m) (blob (Packed.shape u b) s.k r m)
  (os.map fun o =>
    let d := Mix.next s t l o
    pay o m i (if b=10 then Page.terminal q d else Page.lane p q (b+1) d high)).sum

def amount (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (i t l : ℕ) (boost high : Bool) :=
  let R := fun r => role blob p q u b s i t l r high
  if boost then 4*R 1 else if l=1 then Mix.spike (R 1) (R 2) (R 5) (R 6)
  else 4*4^l*R 0

def localPrice (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (i t l : ℕ) (boost : Bool) :=
  let v := amount blob p q u b s i t l boost
  let w := if b<2 ∨ b=10 then 0 else Page.cap q-s.k-s.x-s.y-(t+l)
  (32768*N u b)^(4-(t+l))*100^27 * End.line w (s.h-l) (v false) (v true)

def P (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State) (i l t : ℕ) :=
  if s.k+(t+l)>8 then 0 else if detailed q b s t l then
    localPrice blob p q u b s i t l false
  else 4^l*fee q u b s.k (t+l) (2*(s.x+s.y)+s.h-l)

def Z (q u b : ℕ) (s : Mix.State) (m : ℕ) :=
  if s.k+m>8 then fee q u b s.k m (2*(s.x+s.y)+s.h) else 0

def W (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State) (i : ℕ) :=
  if detailed q b s 1 0 then localPrice blob p q u b s i 1 0 true
  else 2*P blob p q u b s i 0 1

def prices (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State) (i : ℕ) :
    Selection.Prices := ⟨P blob p q u b s i, Z q u b s, W blob p q u b s i⟩

end Uniform2754.ChainCompact.Full
