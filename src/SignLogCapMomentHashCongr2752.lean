import SignLogCapMomentPrefix2752

/-! # Hash congruence of the stage stops (CERT.3.2.7)

See docs/reduction/SignLogCapMomentObs2752.md, section "Hash context". The stop predicates of the
fresh tail read the hash only at the seed `SaltWire.seed z` and at the scan index
`SaltWire.index z h i`, and the index reads the hash only at the seed. So two hashes that agree
at both give the same stops.

* `index_congr`, `scanAt_congr`, `ready_congr`, `cut_congr`, `stageEnd_congr`, `stop_congr`.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
noncomputable section
set_option autoImplicit false

variable {z tree : MachineState} {h h' : Hash} {mark : Mark}

theorem index_congr (e : @Eq (BitVec 256) (h (SaltWire.seed z)) (h' (SaltWire.seed z))) (i : ℕ) :
    SaltWire.index z h i = SaltWire.index z h' i := by
  unfold SaltWire.index
  rw [e]

theorem saved_congr {s : MachineState} (e : @Eq (BitVec 256) (h (SaltWire.seed z)) (h' (SaltWire.seed z)))
    (d : Signer.Scan.Saved z h s) : Signer.Scan.Saved z h' s where
  message := d.message
  lo := by rw [← e]; exact d.lo
  hi := by rw [← e]; exact d.hi
  limits := d.limits

theorem carry_congr {s : MachineState} (e : @Eq (BitVec 256) (h (SaltWire.seed z)) (h' (SaltWire.seed z)))
    (d : LogCap.Carry z tree h mark s) : LogCap.Carry z tree h' mark s where
  saved := saved_congr e d.saved
  table := d.table
  tokens := d.tokens
  path := d.path
  high := d.high
  seed := d.seed
  counts := d.counts
  stored := d.stored
  pads := d.pads

theorem scanAt_congr {fs : History Place} {i j : ℕ} {s : MachineState}
    (e : @Eq (BitVec 256) (h (SaltWire.seed z)) (h' (SaltWire.seed z))) (d : LogCap.ScanAt z tree h mark fs i j s) :
    LogCap.ScanAt z tree h' mark fs i j s where
  live := d.live
  order := d.order
  pc := d.pc
  header := d.header
  lo := by rw [← e]; exact d.lo
  hi := by rw [← e]; exact d.hi
  ix := d.ix
  bound := d.bound
  paid := d.paid
  length := d.length
  both := d.both
  target := d.target
  carry := carry_congr e d.carry

theorem ready_congr (e : @Eq (BitVec 256) (h (SaltWire.seed z)) (h' (SaltWire.seed z))) {i j : ℕ} {s : MachineState} :
    LogCap.Ready z tree h mark i j s ↔ LogCap.Ready z tree h' mark i j s :=
  ⟨fun ⟨fs, d⟩ => ⟨fs, scanAt_congr e d⟩, fun ⟨fs, d⟩ => ⟨fs, scanAt_congr e.symm d⟩⟩

theorem cut_congr (e : @Eq (BitVec 256) (h (SaltWire.seed z)) (h' (SaltWire.seed z))) {i j : ℕ} {s : MachineState} :
    LogCap.Cut (LogCap.Ready z tree h mark) i j s ↔ LogCap.Cut (LogCap.Ready z tree h' mark) i j s := by
  unfold LogCap.Cut
  exact ⟨fun c => c.imp (ready_congr e).mp id, fun c => c.imp (ready_congr e).mpr id⟩

theorem stageEnd_congr (e : @Eq (BitVec 256) (h (SaltWire.seed z)) (h' (SaltWire.seed z))) {i j : ℕ}
    (ei : @Eq (BitVec 256) (h (SaltWire.index z h i)) (h' (SaltWire.index z h' i))) {l : Signer.Scan.Attached.Layer}
    {v : MachineState} : StageEnd z tree h mark i j l v ↔ StageEnd z tree h' mark i j l v := by
  unfold StageEnd
  constructor
  · rintro ⟨fs, old, d, p, a, b, c⟩
    exact ⟨fs, old, d, p, scanAt_congr e a, by rw [← ei]; exact b, c⟩
  · rintro ⟨fs, old, d, p, a, b, c⟩
    exact ⟨fs, old, d, p, scanAt_congr e.symm a, by rw [ei]; exact b, c⟩

theorem stop_congr (e : @Eq (BitVec 256) (h (SaltWire.seed z)) (h' (SaltWire.seed z))) {i j : ℕ}
    (ei : @Eq (BitVec 256) (h (SaltWire.index z h i)) (h' (SaltWire.index z h' i))) (s : Fin 3) {v : MachineState} :
    Stop z tree h mark i j s v ↔ Stop z tree h' mark i j s v := by
  unfold Stop
  exact or_congr (stageEnd_congr e ei) (or_congr (cut_congr e) (cut_congr e))

#print axioms index_congr
#print axioms scanAt_congr
#print axioms ready_congr
#print axioms cut_congr
#print axioms stageEnd_congr
#print axioms stop_congr

end
end Alias29.U2752.LogCap.Price
