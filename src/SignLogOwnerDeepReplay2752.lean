import SignLogA5Stamp2752
import SignLogRingTwinFirst2752

/-! See SignLogOwnerDeepReplay2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.RingRows
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (query_word)
open Alias29.U2752.PacketClassifier (classifyWords)
open Alias29.U2752.MaskClasses (row2752)
open Alias29.U2752.OfferClass (offerWords)
open Uniform2752.Digest (Place)

def OutsideEq (h g : Hash) := ∀ q, row2752 q = none → h q = g q

structure FixedStamp (h : Hash) (s t : MachineState) (b o : ℕ) : Prop where
  original : Stamped h s t b o
  replay : ∀ g, OutsideEq h g → ∀ p, RowHeader s p → Stamped g s t b o

variable {s t u : MachineState} {h g : Hash} {b c d o n : ℕ}

theorem FixedStamp.trans (a : FixedStamp h s t b o) (z : FixedStamp h t u c d) :
    FixedStamp h s u (b+c) (o+d) := by
  refine ⟨a.original.trans z.original,?_⟩
  intro g eq p hdr
  have next : RowHeader t p := by rw [RowHeader,a.original.frame 4096 (by decide)]; exact hdr
  exact (a.replay g eq p hdr).trans (z.replay g eq p next)

theorem FixedStamp.weaken (a : FixedStamp h s t b o) (more : o ≤ d) :
    FixedStamp h s t b d :=
  ⟨a.original.weaken more,fun g eq p hdr => (a.replay g eq p hdr).weaken more⟩

theorem FixedStamp.refl (h : Hash) (s : MachineState) : FixedStamp h s s 0 0 :=
  ⟨Stamped.refl h s,fun g _ _ _ => Stamped.refl g s⟩

theorem FixedStamp.ordinary (h : Hash) (run : Steps Signer.image s n c t)
    (low : 0x6a8c ≤ s.pc.toNat) (high : s.pc.toNat ≤ 0x6cf8) (lim : n ≤ 40) (le : n ≤ c)
    (fr : Frame s t) : FixedStamp h s t 0 c :=
  ⟨Stamped.ordinary h run low high lim le fr,fun g _ _ _ =>
    Stamped.ordinary g run low high lim le fr⟩

theorem FixedStamp.steps (h : Hash) (run : Steps Signer.image s n n t)
    (low : 0x6a8c ≤ s.pc.toNat) (high : s.pc.toNat ≤ 0x6cf8) (lim : n ≤ 40)
    (fr : Frame s t) : FixedStamp h s t 0 n :=
  FixedStamp.ordinary h run low high lim le_rfl fr

def DeepSerial (v : Word) : Prop := 2 ≤ v.toNat / 2^26 % 64

theorem deepRange {i j k : ℕ} (small : i < 2049) (lo : 2 ≤ j) (hi : j ≤ 45)
    (deg : k ≤ 255) : DeepSerial (w (Twin.initial i j + 256*k)) := by
  unfold DeepSerial Twin.initial w
  rw [BitVec.toNat_ofNat]
  omega

theorem deepOutside {q : Query} (one : q.1 = 0) (tag : Alias29.U2752.SignerLog.Scan.TargetStages.Packets.w0 q % 256 = 231)
    (high : 2 ≤ Alias29.U2752.SignerLog.Scan.TargetStages.Packets.w1 q / 2^26 % 64) : row2752 q = none := by
  have kind : classifyWords (Alias29.U2752.SignerLog.Scan.TargetStages.Packets.w0 q) (Alias29.U2752.SignerLog.Scan.TargetStages.Packets.w1 q) = .other := by
    unfold classifyWords
    dsimp only
    have notOne := Nat.ne_of_gt high
    have zero := Nat.ne_of_gt (Nat.lt_trans (by decide : 0 < 1) high)
    rw [if_pos tag,if_neg (fun a => notOne a.2),if_neg (fun a => zero a.2),
      if_neg (fun a => Nat.not_lt_of_ge high a.2.2)]
  apply Alias29.U2752.SignerLog.Scan.TargetStages.Packets.row_none one (by omega)
  · rw [kind]; rfl
  · simp [offerWords,tag]
  · rw [kind]; rfl

theorem OutsideEq.answer {p : Place} (eq : OutsideEq h g) (port : Port s)
    (hdr : RowHeader s p) (deep : DeepSerial (s.getMem 4104)) :
    RingRows.answer h s = RingRows.answer g s := by
  unfold RingRows.answer
  apply congrArg (writeHash s)
  apply eq
  let words := fun i => s.getMem (4096 + w (8*i))
  rw [hashInput_eq_mkQuery s 4096 1 le_rfl words port.input port.len
    (by decide) (by decide) (fun _ _ => rfl)]
  apply deepOutside rfl
  · rw [Alias29.U2752.SignerLog.Scan.TargetStages.Packets.w0,query_word 1 le_rfl words (by decide)]
    change (s.getMem 4096).toNat % 256 = 231
    rw [show (s.getMem 4096).toNat = 256 * Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos p + 231 from hdr]
    omega
  · rw [Alias29.U2752.SignerLog.Scan.TargetStages.Packets.w1,query_word 1 le_rfl words (by decide)]
    exact deep

#print axioms FixedStamp.trans
#print axioms FixedStamp.weaken
#print axioms FixedStamp.refl
#print axioms FixedStamp.ordinary
#print axioms FixedStamp.steps
#print axioms deepRange
#print axioms deepOutside
#print axioms OutsideEq.answer
end Alias29.U2752.Signer.Scan.RingRows
end
