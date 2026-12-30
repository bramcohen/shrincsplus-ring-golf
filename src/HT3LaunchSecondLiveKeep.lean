import HT3LiveSecondReturnKeep
import HT3LaunchLiveHeap2752

/-! Statement and proofs; built by the lead before landing.

The first parent insertion after the second pair keeps every heap word outside the tracked changes. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem SecondPair.live_keep {m : Mode} {h : Hash} {s v t u : MachineState} {k : Nat}
    {a : BitVec 256} {base : Word} (b : SecondPair m h s v t) (f : FourthSeek m h s v k)
    (tab : SecondTable t) (out : Matched.Inserted base t u a 0 1) :
    ∀ q : Word, 0x80000 ≤ q.toNat → q.toNat < 0xb2010 → q ∉ changes128 →
      u.getMem q = s.getMem q := by
  intro q lo hi safe
  have ne (p : Word) (hp : p ∈ changes128) : q ≠ p := fun eq => safe (eq ▸ hp)
  exact (b.inserted_keep tab out q ⟨.inr (by omega), .inl (by omega), ne _ (by decide),
      ne _ (by decide)⟩ (ne _ (by decide)) (.inl (by omega))).trans
    (f.keep q ⟨lo, hi, ne _ (by decide), ne _ (by decide), ne _ (by decide), ne _ (by decide)⟩
      (ne _ (by decide)) (ne _ (by decide)))

#print axioms SecondPair.live_keep
end Alias29.U2752.HT3.Launch
