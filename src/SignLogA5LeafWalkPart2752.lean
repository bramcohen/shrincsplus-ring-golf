import SignLogA5LeafNoRefresh2752

namespace Alias29.U2752.Signer.HT3Marks.Ordered
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.FieldTree
open Alias29.Images.Tree (seed128)
open Uniform2752.Asked (calls calls_bind calls_pure)
open HT3.Launch.Group (CallTrace)
open LeafMark (Mode)
open HT3Coeff (coefs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

variable {s t : MachineState} {g i k : Nat} {h : Hash} {sk : SecretKey}

theorem walkPart (sk : SecretKey) (h : Hash) (n : Nat) (co : List Nat) (hg : g < 35) :
    calls h (Top.walk sk (LeafMark.size g+n) (12*g) co) =
      (calls h (coefsM (seed128 sk) 3 0 g) ++ leafCalls h (12*g) (LeafMark.size g) (coefs h sk g)) ++
        calls h (Top.walk sk n (12*g + LeafMark.size g) (coefs h sk g)) := by
  let k := LeafMark.size g - 1
  have size : LeafMark.size g = k+1 := by unfold k LeafMark.size; omega
  have tail := noRefresh (i := 12*g+1) (k := k) sk h n (coefs h sk g)
    (by omega) (by unfold k LeafMark.size; omega)
  have eq : evalWithAnswerFn h (coefsM (seed128 sk) 3 0 g) = coefs h sk g :=
    HT3Coeff.ideal h (seed128 sk) g
  rw [size,Nat.succ_add,Top.walk,Top.refresh,if_pos (show 12*g % 12 = 0 by omega),
    show 12*g / 12 = g by omega,leafCalls]
  simp only [calls_bind,calls_pure,List.append_nil,eq]
  rw [tail,show 12*g+1+k = 12*g+(k+1) by omega]
  simp only [List.append_assoc]

#print axioms walkPart
end Alias29.U2752.Signer.HT3Marks.Ordered
