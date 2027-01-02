import Uniform2752NonceMixedBirth
import Uniform2752NonceFocusedInput

/-! NonceMixedTrace2752. Charge each right call to a slot or public query. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan.Stores.Owner (Height)
open Uniform2752.Digest (Place)
open Uniform2752.Reader.Prep.Measure.Owner (reads)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (vectorAt Snapshot)
open Issue (Prefix TracePrefix ownerStop)
open Cache (Slot Hot)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

def GoodAt (p : Place) (g : Hash) {h : Height} (K : Slot h → Prop)
    (s t : MachineState) (n : ℕ) :=
  Prefix image g ownerStop s t n ∧
  ∃ qs, TracePrefix g ownerStop s t n qs ∧ ∀ q ∈ qs,
    permitted (.leaf p) q ∧
    _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.tracked (vectorAt p (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.canonical p) g) K q

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery ring_low)
open ShrincsGolfCandidate.S2795.Wire (unpackWord)

theorem checkedDependency {a : Uniform2752.Reuse.Mask.Addr}
    (r : Uniform2754.Calls.Wire.Ring) (ok : permitted a (ringQuery r)) :
    ownerChecked a (ringQuery r) := by
  apply checkedRing ok
  have low : (ringQuery r).2.toNat % 256 = 231 := by
    simp only [ringQuery,BitVec.toNat_ofNat,Nat.mod_eq_of_lt r.bound,ring_low]
  simp only [unpackWord,BitVec.extractLsb'_toNat,Nat.mul_zero,Nat.shiftRight_zero]
  omega

#print axioms checkedDependency

namespace GoodAt
variable {h : Height} {K L : Slot h → Prop} {p : Place} {g : Hash}
    {s t u : MachineState} {n m : ℕ}

theorem forget (a : GoodAt p g K s t n) : good g ownerStop (.leaf p) s t n := by
  obtain ⟨path,qs,tr,all⟩ := a
  refine ⟨path,qs,tr,?_⟩
  intro q mem
  obtain ⟨ok,pub|⟨o,t,i,k,z,born,live,eq⟩⟩ := all q mem
  · exact ⟨ok,fun none => by rw [pub.2] at none; cases none⟩
  · subst q
    exact checkedDependency _ ok

theorem mono (a : GoodAt p g K s t n) (inc : ∀ z, K z → L z) : GoodAt p g L s t n := by
  obtain ⟨path,qs,tr,all⟩ := a
  refine ⟨path,qs,tr,?_⟩
  intro q mem
  obtain ⟨perm,pub|⟨o,t,i,k,z,born,live,eq⟩⟩ := all q mem
  · exact ⟨perm,.inl pub⟩
  · exact ⟨perm,.inr ⟨o,t,i,k,z,born,inc z live,eq⟩⟩

theorem trans (a : GoodAt p g K s t n) (b : GoodAt p g K t u m) :
    GoodAt p g K s u (n+m) := by
  obtain ⟨path,xs,tr,left⟩ := a
  obtain ⟨next,ys,run,right⟩ := b
  exact ⟨path.trans next,xs ++ ys,tr.trans run,fun q mem =>
    (List.mem_append.mp mem).elim (left q) (right q)⟩

theorem dry (a : Dry g s t n) : GoodAt p g K s t n :=
  ⟨a.1,[],a.2,by simp⟩

theorem hash (go : ¬ ownerStop s) (op : fetch image s = some (.base .ECALL))
    (mode : s.getReg .x5 = 0) (valid : hashArgumentsValid s = true)
    (ok : permitted (.leaf p) (hashInput s))
    (hit : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.tracked (vectorAt p (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.canonical p) g) K (hashInput s)) :
    GoodAt p g K s (writeHash s (g (hashInput s))) 1 :=
  ⟨Prefix.hash go op mode valid,[hashInput s],TracePrefix.hash go op mode valid,
    by simpa using And.intro ok hit⟩

theorem atRead (a : GoodAt p g K s t n) (m : ℕ) (le : m ≤ n) (q : Query)
    (mem : q ∈ reads g s m) :
    _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.tracked (vectorAt p (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.canonical p) g) K q := by
  obtain ⟨_,qs,tr,all⟩ := a
  have eq := tr 0
  rw [Nat.zero_add] at eq
  change Canon.L image ownerStop g s n = qs ++ [] at eq
  rw [List.append_nil] at eq
  refine (all q ?_).2
  rw [← eq,← Nat.add_sub_of_le le,(Canon.calls_split m s (n-m)).1]
  exact List.mem_append_left _ mem

theorem valid {sk : SecretKey} {q : Hash} {r e : Snapshot p} {v : MachineState}
    (a : GoodAt p g (Hot (d := r.height) v) s t n)
    (real : r.Realized sk q) (ret : r.Returns v) (same : r.present = e.present) :
    ∀ j ≤ n, ∀ x ∈ reads g s j,
      _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.allowed (vectorAt p (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.canonical p) g) e x :=
  fun j le x mem => _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.trackedAllowed real ret same (a.atRead j le x mem)

#print axioms forget
#print axioms mono
#print axioms trans
#print axioms dry
#print axioms hash
#print axioms atRead
#print axioms valid
end GoodAt
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
