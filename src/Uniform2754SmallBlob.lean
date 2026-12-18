import Uniform2754SmallChecked
import Uniform2754ChainCompactEndGrid
namespace Uniform2754.Small.Digits
open Finset ChainActive ChainCompact ChainCompact.End
open Short2755.Primary.RootGame.Alias29 Reentry Reentry.Paired.ChainHistory Reentry.ChainBins.Spill
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
set_option exponentiation.threshold 300000

theorem fits (n blob : ℕ) : Sized n (End.matrix n blob) := by
  intro a c _ j _
  unfold End.matrix End.row fieldAt
  exact (Nat.mod_lt _ (show 0 < 2^160 by decide)).trans (by decide)

def face (n blob a c j : ℕ) :=
  if a+c ≤ n then
    if j=0 then End.matrix n blob a c 0 + Packed.totalN (fun i => End.matrix n blob a c (i+1)) 12
    else End.matrix n blob a c j
  else 0

def target (n blob : ℕ) : ℕ :=
  Packed.totalN (fun c =>
    Packed.totalN (fun a =>
      Packed.totalN (fun j => face n blob a c j * (2^264)^j) 13 *
        (2^3432)^a) (n+1) * ((2^3432)^(n+1))^c) (n+1)

theorem target_eq (n blob : ℕ) : target n blob = pack n (End.matrix n blob) := by
  simp only [target,face,Packed.totalNeq,pack,Alias29.Radix.encode,digits,cell,base]
  rfl

def confirms (u b k t l r blob : ℕ) :=
  decide (result u b k t l r = (target (k+(t+l)) blob:ℤ))

variable {H : Type} [Fintype H] [DecidableEq H] {s : H → Kind} {P : Finset H}
  {u b k t r blob : ℕ}

theorem plainBlob (hn : centers s P = k) (hm : P.card = k+t) (hs : P.card ≤ 8)
    (kinds : NaturalKinds (fun j : ↥P => s j.val))
    (pay : confirms u b k t 0 0 blob = true) :
    Checked (k+t) k (grid u b s P false false 0) (End.matrix (k+t) blob) := by
  apply plain hn hm hs kinds (fits _ blob)
  unfold confirms at pay; simpa only [target_eq,Nat.add_zero] using of_decide_eq_true pay

theorem markedBlob (hn : centers s P = k) (hm : P.card = k+(t+1)) (hs : P.card ≤ 8)
    (kinds : NaturalKinds (fun j : ↥P => s j.val)) (x : ↥P) (hx : s x.val ≠ .center)
    (pay : confirms u b k t 1 r blob = true) :
    Checked (k+(t+1)) k (roleGrid u b s P x (role r)) (End.matrix (k+(t+1)) blob) := by
  apply marked hn hm hs kinds x hx (fits _ blob)
  unfold confirms at pay; simpa only [target_eq] using of_decide_eq_true pay

#print axioms plainBlob
#print axioms markedBlob
end Uniform2754.Small.Digits
