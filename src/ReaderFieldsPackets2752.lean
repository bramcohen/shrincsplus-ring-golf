import ReaderFieldsTrace2752
import SignLogPacketClass2752

/-! Local salt exclusion at all nine post-startup packet constructors. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Packets (w0)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (digit)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

inductive OwnerPacket (q : Query) : Prop
  | prf (tag : w0 q % 256 = 1)
  | chain (tag : w0 q % 256 = 0)
  | top (tag : w0 q % 256 = 0)
  | suffix (tag : w0 q % 256 = 0)
  | branch (tag : w0 q % 256 = 0)
  | offer (p : Place) (i : Fin 4) (tag : w0 q = digit p i * 4096 + (4 + 256 * i.val))
  | ring (tag : w0 q % 256 = 231)
  | root (tag : w0 q % 256 = 0)
  | join (tag : w0 q % 256 = 0)

theorem OwnerPacket.no_seed {q : Query} (pkt : OwnerPacket q) : unpackWord q.2 0 ≠ 2 := by
  intro eq
  have two : w0 q = 2 := by unfold w0; rw [eq]; rfl
  cases pkt <;> omega

theorem common_packets {h g : Hash} {qs rs : List Query} {p : Place}
    (allowed : ∀ q ∈ qs, permitted (.leaf p) q)
    (packets : ∀ q ∈ qs, q ∈ rs → OwnerPacket q)
    (fixed : ∀ q : Query, unpackWord q.2 0 ≠ 3 → unpackWord q.2 0 ≠ 2 → h q = g q) :
    ∀ q ∈ qs, q ∈ rs → h q = g q :=
  common_except_seed allowed (fun q => unpackWord q.2 0 = 2) fixed
    (fun q l r => (packets q l r).no_seed)

#print axioms OwnerPacket.no_seed
#print axioms common_packets
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
