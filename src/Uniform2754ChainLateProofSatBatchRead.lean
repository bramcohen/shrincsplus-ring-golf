import Uniform2754ChainLateProofSatBatch
namespace Uniform2754.DirectKernel
open Finset Alias29.Radix
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {G L R cap : ℕ} {X : Type} [Fintype X]

theorem recoverPrefix (R z L : ℕ) :
    pack R (fun j : Fin L => unpack R z j.val) Fin.val = z % R^L := by
  rw [pack,Fin.sum_univ_eq_sum_range (fun j => unpack R z j * R^j)]
  induction L with
  | zero => simp [Nat.mod_one]
  | succ L ih =>
    rw [sum_range_succ,ih,pow_succ,Nat.mod_mul,field,Nat.mul_comm (R^L)]

def rowData (bits L : ℕ) (W : Fin G → ℕ) :=
  ∑ g, W g * (2^(bits*L))^g.val

theorem dataEq (bits L : ℕ) (V : Fin G → ℕ) :
    rowData bits L (fun g => V g % (2^bits)^L) =
      bundle (2^bits) (fun g (i : Fin L) => unpack (2^bits) (V g) i.val) := by
  unfold rowData bundle
  apply sum_congr rfl
  intro g _
  dsimp only
  rw [←recoverPrefix,pack,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [pow_mul (2:ℕ) bits L,←pow_mul (2^bits) L g.val,Nat.mul_comm L g.val,pow_add]
  ring

theorem batchRead (bits : ℕ) (x : X → ℕ) (dx : X → ℕ)
    (V W : Fin G → ℕ) (hl : 0 < L)
    (fit : ∀ i, dx i < L) (unique : Function.Injective dx)
    (hv : ∀ i, x i ≤ cap)
    (small : ∀ g, 2*cap*(∑ j : Fin L, unpack (2^bits) (V g) j.val) < 2^bits)
    (cache : ∀ g, W g = V g % (2^bits)^L)
    {z : ℕ} (ok : grab bits L G (pack (2^bits) x dx * rowData bits L W) = z)
    (g : Fin G) :
    slice (bits*L) g.val z = slice bits (L-1) (pack (2^bits) x dx * V g) := by
  rw [←ok,grab_eq _ _ _ _ hl,answersAt _ _ _ _ _ hl g.isLt,
    show W = fun g => V g % (2^bits)^L from funext cache,dataEq,slice_eq,
    batchMiddle x dx _ hl fit unique hv small (by positivity),recoverPrefix,slice_eq]
  let a := pack (2^bits) x dx
  have same : a * (V g % (2^bits)^L) % (2^bits)^L = a * V g % (2^bits)^L :=
    Nat.mul_mod_mod _ _ _
  have trunc (y : ℕ) : unpack (2^bits) (y % (2^bits)^L) (L-1) = unpack (2^bits) y (L-1) := by
    rw [field,field,show (2^bits)^L = (2^bits)^(L-1)*2^bits by rw [←pow_succ,Nat.sub_add_cancel hl],
      Nat.mod_mul_right_div_self,Nat.mod_mod]
  exact (trunc _).symm.trans ((congrArg (fun t => unpack (2^bits) t (L-1)) same).trans (trunc _))

#print axioms batchRead
end Uniform2754.DirectKernel
