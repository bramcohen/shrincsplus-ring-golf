import SignLogA5LeafWalkPart2752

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

theorem groupsTrace (a : LeafAll.Groups .sign h (seed128 sk) g s t) (co : List Nat) :
    CallTrace .sign h s t (LeafMark.Fold.total (LeafAll.partSteps .sign) g (35-g))
      (calls h (Top.walk sk (412-12*g) (12*g) co)) := by
  induction a generalizing co with
  | last q =>
    rw [show 412-12*34 = LeafMark.size 34 + 0 by decide,walkPart sk h 0 co q.bound]
    rw [Top.walk,calls_pure,List.append_nil]
    exact partTrace q
  | @next g s u v t hg q rest ih =>
    have rem : 412-12*g = LeafMark.size g + (412-12*(g+1)) := by
      rw [LeafMark.full_size hg]; omega
    rw [rem,walkPart sk h _ co q.bound,
      show 12*g + LeafMark.size g = 12*(g+1) by rw [LeafMark.full_size hg]; omega,
      show 35-g = (35-(g+1))+1 by omega,LeafMark.Fold.total.eq_2]
    exact (partTrace q).trans (ih (coefs h sk g))

#print axioms groupsTrace
end Alias29.U2752.Signer.HT3Marks.Ordered
