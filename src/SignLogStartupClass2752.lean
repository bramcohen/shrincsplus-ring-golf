import Top2752ScanNode
import SignLogTargetDomain2752

/-! Classify the actual calls before forgetting their circuit kind.
See SignLogStartupGuards2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (mkQuery unpackWord query_word)
open Alias29.Images.FieldTree (wireCircuit wirePrf Node TAG_PRF TAG_CIRCUIT hiMaskOf)
open Alias29.U2752.Top (packHdr0_fields)
open Alias29.U2752.MaskClasses (inG hG G2752 row2752)
open Alias29.U2752.PacketClassifier (classifyQuery classify_mk classifyWords)
open Alias29.Contest.SaltWire (seed block)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

theorem top_header (w v : ℕ) (tag : w % 256 = 0) (layer : w / 4096 % 16 = 3)
    (kind : w / 256 % 16 = 0 ∨ w / 256 % 16 = 1 ∨ w / 256 % 16 = 2) :
    inG (classifyWords w v) := by
  rcases kind with hk|hk|hk <;>
    simp [classifyWords,tag,layer,hk] <;> split_ifs <;> trivial

-- Keep the query abstract when exposing membership. Reducing the
-- classifier on a concrete mkQuery also unfolds the packet decoder.
private theorem classified_row (q : Query) (u v : ℕ)
    (eq : classifyQuery q = classifyWords u v) (g : inG (classifyWords u v)) :
    row2752 q = none := by
  apply hG
  rw [G2752, Set.mem_setOf_eq, eq]
  exact g

theorem common_mk (w : ℕ → BitVec 64) (tag : (w 0).toNat % 256 < 2)
    (g : inG (classifyWords (w 0).toNat (w 1).toNat)) :
    common (mkQuery 1 (by decide) w) := by
  have ne : (w 0).toNat ≠ 3 := by omega
  constructor
  · rw [query_word 1 (by decide) _ (show 0 < 8 * 1 by decide)]
    intro e
    exact ne (by rw [e]; rfl)
  · exact classified_row _ _ _ (classify_mk w ne) g

theorem common_circuit (k w j i st : ℕ) (ns : List Node)
    (kind : k = 0 ∨ k = 1 ∨ k = 2) :
    common (wireCircuit 1 (by decide) k 3 w j i st ns) := by
  obtain ⟨tag,hk,layer,_⟩ := packHdr0_fields TAG_CIRCUIT k 3 j i st (hiMaskOf ns)
  unfold wireCircuit
  apply common_mk
  · simp only [if_true]
    rw [tag]
    decide
  · simp only [if_true]
    apply top_header
    · exact tag
    · exact layer
    · rw [hk]
      omega

private theorem prf_header (u v : ℕ) (tag : u % 256 = 1) :
    inG (classifyWords u v) := by
  simp [classifyWords,tag,inG]

theorem common_prf (b : Bool) (w j i : ℕ) (sk : BitVec 128) :
    common (wirePrf b 3 w j i sk) := by
  have tag := (packHdr0_fields TAG_PRF (if b then 1 else 0) 3 j i 0 0).1
  unfold wirePrf
  apply common_mk
  · simp only [if_true]
    rw [tag]
    decide
  · simp only [if_true]
    exact prf_header _ _ tag

theorem common_seed (s : MachineState) : common (seed s) := by
  refine ⟨?_,seed_row s⟩
  simp only [seed,block,query_word 1 (by decide) _ (show 0 < 8*1 by decide)]
  exact (show (2 : BitVec 64) ≠ 3 by decide)

#print axioms top_header
#print axioms classified_row
#print axioms prf_header
#print axioms common_mk
#print axioms common_circuit
#print axioms common_prf
#print axioms common_seed
end Alias29.U2752.SignerLog.Scan.TargetStages
