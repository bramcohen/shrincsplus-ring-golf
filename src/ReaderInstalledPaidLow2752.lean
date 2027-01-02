import ReaderInstalledForwardStart2752
import ReaderInstalledLow2752
import ReaderInstalledHeader2752
import ReaderInstalledRealize2752
import SignStartupGuard
import LegacyImages2752

/-! See ReaderInstalledProducer2752 §35. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Verifier
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.PackValue (triple)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Loc Lab)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (privateLab Genuine deepHeader deepPosition asNodes)
open RowRead (lowNumber depth_eq params)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {x : Paid} {d w z s i a b u d₀ w₀ z₀ : MachineState} {y : ℕ} {U₀ : Loc → Lab}

theorem Paid.privateWords (x : Paid) :
    x.entry.getMem 16 = (Unpack.node (privateLab x.sk).val).lo ∧
    x.entry.getMem 24 = (Unpack.node (privateLab x.sk).val).mid := by
  have start : x.entry = initialState legacy2752 .sign (x.sk,x.m) :=
    legacy_initial (x.sk,x.m)
  have keys := (Alias29.Images.StartupGuard.initial_inputs legacy2752 x.sk x.m rfl rfl
    Signer.layout_ok Signer.size_lt_limit).key
  rw [start]
  constructor
  · refine (keys 2 (by decide)).trans ?_
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Unpack.node,
      privateLab,BitVec.toNat_ofNat]
    <;> rfl
  · refine (keys 3 (by decide)).trans ?_
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Unpack.node,
      privateLab,BitVec.toNat_ofNat,Nat.div_div_eq_div_mul]
    <;> rfl

theorem ForwardStored.low (log : ForwardStored x.h x.p x.entry z a)
    (f : Front x d w y u z a b) (launch : Launch x d w)
    (r : Retained x d₀ w₀ z₀ s i) (g : Genuine x.h x.sk U₀)
    (n : ℕ) (hn : n = 1 ∨ 4 ≤ n ∧ n < 48) :
    (triple b.mem n).toNat = lowNumber r.a (asNodes U₀ (deepPosition r.a)) n := by
  obtain ⟨seed,v,⟨m,t,meta,input,path,last,out⟩,kept⟩ := log
  rw [← depth_eq r] at input path out
  have left := (meta.outside 16 (by decide) (by decide) (.inl (by decide))).trans
    ((seed 16 (.inl rfl)).trans x.privateWords.1)
  have right := (meta.outside 24 (by decide) (by decide) (.inl (by decide))).trans
    ((seed 24 (.inr rfl)).trans x.privateWords.2)
  have eq := g.equations r.a (deepPosition r.a) (deepHeader r.a)
  have done := eq.reached path (params r f launch meta) input left right
  exact done.low out kept f.pair.fixed n hn

#print axioms Paid.privateWords
#print axioms ForwardStored.low
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
