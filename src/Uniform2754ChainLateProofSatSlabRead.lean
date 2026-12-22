import Uniform2754ChainLateProofSatSlab
import Uniform2754ChainLateProofSatPooled
import Uniform2754ChainLateProofSatChannels
namespace Uniform2754.DirectKernel
open Alias29.Radix
set_option exponentiation.threshold 1024

abbrev Lines := ℕ → ℕ → Bool → Bool → ℕ → ℕ × ℕ

def Lines.rate (L : Lines) (k e l : ℕ) (i o : Bool) (t s : ℕ) :=
  let (X,Z) := L e l i o t
  ((Z / (X^29)^k) % X^29) / X^s % X

def Lines.slab (L : Lines) (d : ℕ) (i o : Bool) : Slab :=
  fun e t => (L e (d-e) i o t).2

def Lines.Valid (L : Lines) (d : ℕ) (i o : Bool) :=
  ∀ e ≤ d, ∀ t < 3, (L e (d-e) i o t).1 = 2^544 ∧ thin ((L.slab d i o) e t)

instance (L : Lines) (d : ℕ) (i o : Bool) : Decidable (L.Valid d i o) := by
  unfold Lines.Valid
  infer_instance

def Lines.word (L : Lines) (d : ℕ) (i o : Bool) := (L.slab d i o).acc d (d+1)

theorem Lines.atCell {L : Lines} {k d e t s : ℕ} {i o : Bool}
    (h : L.Valid d i o) (he : e ≤ d) (ht : t < 3) (hs : s ≤ 28) :
    unpack (2^544) ((L.slab d i o) e t) (29*k+s) =
      L.rate k e (d-e) i o t s := by
  simp only [rate,slab,(h e he t ht).1]
  rw [←shiftEntry,←clipEntry _ _ 29 s (by omega),field,
    Nat.shiftRight_eq_div_pow,pow_mul (2:ℕ) 544 (29*k),pow_mul (2^544:ℕ) 29 k]

end Uniform2754.DirectKernel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Sparse Contacts Paths Batch
noncomputable section
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2200000

theorem fromLines {L : _root_.Uniform2754.DirectKernel.Lines} {A : Deck} {k d s : ℕ} {i o : Bool}
    (ok : L.Valid d i o) (hk : k+d ≤ 28) (hs : s ≤ k+d)
    (rates : Channels.Valid L.rate A k d i) :
    Blend.combine A 28 k d i o s = _root_.Uniform2754.DirectKernel.slice 544 (29*k+s) (L.word d i o) := by
  have cap : (L.slab d i o).Fits d := fun e he t ht => (ok e he t ht).2
  have le : s ≤ 28 := by omega
  rw [Blend.combine,sumRow,_root_.Uniform2754.DirectKernel.Lines.word,_root_.Uniform2754.DirectKernel.Slab.acc_eq,_root_.Uniform2754.DirectKernel.slice,Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow,pow_mul,←_root_.Alias29.Radix.field,_root_.Uniform2754.DirectKernel.Slab.read cap (by omega) (by omega)]
  refine Finset.sum_congr rfl fun e he => ?_
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp he)
  rw [_root_.Uniform2754.DirectKernel.Slab.atSum,_root_.Uniform2754.DirectKernel.Lines.atCell ok h (by decide : 0 < 3) le,
    _root_.Uniform2754.DirectKernel.Lines.atCell ok h (by decide : 1 < 3) le,_root_.Uniform2754.DirectKernel.Lines.atCell ok h (by decide : 2 < 3) le]
  rw [rates e h o 0 s (by decide) hs,rates e h o 1 s (by decide) hs,
    rates e h o 2 s (by decide) hs]
  rfl

#print axioms fromLines
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
