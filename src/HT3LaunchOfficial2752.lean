import HT3LaunchDown2752
import LeafRunSplit2752
import ExecutionChargeAlgebra

/-! Recover the actual machine run between independently established
cuts on the same loaded execution. The exact block difference forces
the later cut to use more fuel. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

private theorem charge_cancel {x y : Execution} {j b : Nat}
    (eq : x.charge j b = y.charge j b) : x = y := by
  cases x
  cases y
  simpa [Execution.charge] using eq

/-- The intervening execution is valid with arbitrary residual fuel. -/
theorem between {m : Mode} {h : Hash} {s u v : MachineState} {a b i j k d : Nat}
    (first : Runs m h s u a b k) (last : Runs m h s v i j (k+d)) (more : 0 < d) :
    a < i ∧ b ≤ j ∧ Runs m h u v (i-a) (j-b) d := by
  have lt : a < i := by
    by_contra! small
    have front := first 0
    have rest := last (a-i)
    rw [Nat.zero_add] at front
    rw [Nat.sub_add_cancel small,front] at rest
    have eq := congrArg Execution.compressions rest
    change k + 0 = (k+d) + _ at eq
    omega
  have le : b ≤ j := by
    have front := first (i-a)
    have rest := last 0
    rw [Nat.zero_add] at rest
    rw [Nat.sub_add_cancel lt.le,rest] at front
    have eq := congrArg Execution.cycles front
    change j + 0 = b + _ at eq
    omega
  refine ⟨lt,le,fun fuel => ?_⟩
  have eq := first (fuel+(i-a))
  rw [Nat.add_assoc,Nat.sub_add_cancel lt.le,last] at eq
  apply charge_cancel (j := b) (b := k)
  rw [← eq,Execution.charge_charge,Nat.add_sub_of_le le]

/-- A common bound for the three requests starting at the leaf ports. -/
structure FromPorts (m : Mode) (h : Hash) (u v : MachineState) (a b i j : Nat) : Prop where
  later : a < i
  monotone : b ≤ j
  path : Runs m h u v (i-a) (j-b) 3
  steps : i-a ≤ 61396
  cycles : j-b ≤ 61837
  next : ∃ t, NextTip m h t v

theorem keygen_from_ports (sk : SecretKey) (h : Hash) :
    ∃ u v i j, LeafAll.AtPorts .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) u ∧
      LeafAll.Split .keygen sk h u 29215308 87035337 380723 ∧
      FromPorts .keygen h u v 29215308 87035337 i j ∧ i ≤ 29276704 ∧ j ≤ 87097174 ∧
      LeafAll.Split .keygen sk h v i j 380726 := by
  obtain ⟨u,early,ports,start⟩ := LeafAll.keygen_split sk h
  obtain ⟨t,v,i,j,late,hi,hj,_,tip⟩ := keygen_next_tip sk h
  obtain ⟨lt,le,path⟩ := between (d := 3) early late (by decide)
  exact ⟨u,v,i,j,ports,start,⟨lt,le,path,by omega,by omega,t,tip⟩,hi,hj,
    LeafAll.Split.of_prefix (le_trans hi (by decide)) late⟩

theorem signer_from_ports (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState legacy2752 .sign (sk,msg)
    ∃ u v i j, LeafAll.AtPorts .sign h (sk.extractLsb' 128 128) 0x1010 0x18d0 u ∧
      LeafAll.SplitOn legacy2752 .sign (sk,msg) h u 31165300 88986565 380723 ∧
      FromPorts .sign h u v 31165300 88986565 i j ∧ i ≤ 31226696 ∧ j ≤ 89048402 ∧
      LeafAll.SplitOn legacy2752 .sign (sk,msg) h v i j 380726 ∧ Retained.Range h s v 0 389340 i := by
  obtain ⟨u,early,ports,start⟩ := LeafAll.signer_split sk msg h
  obtain ⟨t,v,i,j,late,hi,hj,_,tip,marks⟩ := signer_next_tip sk msg h
  obtain ⟨lt,le,path⟩ := between (d := 3) early late (by decide)
  exact ⟨u,v,i,j,ports,start,⟨lt,le,path,by omega,by omega,t,tip⟩,hi,hj,
    LeafAll.Split.of_prefix (le_trans hi (by decide)) late,marks⟩

#print axioms between
#print axioms keygen_from_ports
#print axioms signer_from_ports
end Alias29.U2752.HT3.Launch
