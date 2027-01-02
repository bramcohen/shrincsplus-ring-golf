import SignLogHeapSearchDet2752
import SignLogPacketClass2752

/-! Packet permissions at each heap phase. See SignLogA5Packets2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (message)
open Alias29.U2752.MaskClasses (row2752)
open scoped Classical
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.TargetStages (permitted)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open Uniform2752.Digest (Place)

def judgeIndex : Layer → ℕ
  | .ht2 => 3
  | .ht1 => 2
  | .ht0 => 1

def treeNumber (p : Place) : Layer → ℕ
  | .ht2 => p.2.2.2.val
  | .ht1 => p.2.2.1.val + 512 * p.2.2.2.val
  | .ht0 => p.2.1.val + 1024 * (p.2.2.1.val + 512 * p.2.2.2.val)

def heapAllowed (p : Place) (l : Layer) (zs : List Query) : Prop :=
  ∀ q ∈ zs, permitted (SignerLog.Scan.TargetStages.addr (judgeIndex l) p) q


open ShrincsGolfCandidate.S2795.Wire (mkQuery query_word)
open SignerLog.Scan.TargetStages.Packets
  (w0 w1 top_row suffix_row branch_row permitted_of_some)
open Signer.Scan.Attached.Route.LowerCall
open LowerFrames (count choose)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

private theorem dropHigh (x y : Word) (n : ℕ) (big : 16 ≤ n) :
    (x ||| (y <<< n)).toNat % 65536 = x.toNat % 65536 := by
  have eq : (x ||| (y <<< n)).setWidth 16 = x.setWidth 16 := by
    ext i hi
    have small : i < n := by omega
    simp [BitVec.getElem_setWidth,BitVec.getElem_shiftLeft,small,
      show ¬ n ≤ i by omega,show i < 64 by omega]
  have out := congrArg BitVec.toNat eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth] at out
  exact out

private theorem treePacket (p : Place) (l : Layer) (w : ℕ → Word)
    (tree : (w 1).toNat = treeNumber p l) (k : ℕ)
    (kind : k = 1 ∨ k = 9 ∨ k = 2)
    (low : (w 0).toNat % 65536 = 4096 * choose l 0 1 2 + 256*k) :
    permitted (SignerLog.Scan.TargetStages.addr (judgeIndex l) p) (TopHash.packet w) ∧
      row2752 (TopHash.packet w) = some (SignerLog.Scan.TargetStages.addr (judgeIndex l) p) := by
  let q := TopHash.packet w
  have zero : w0 q = (w 0).toNat := by
    unfold w0 q TopHash.packet
    rw [query_word 1 le_rfl w (by decide)]
  have one : w1 q = treeNumber p l := by
    unfold w1 q TopHash.packet
    rw [query_word 1 le_rfl w (by decide)]
    exact tree
  have d : choose l 0 1 2 ≤ (2 : ℕ) := by cases l <;> decide
  have tag : w0 q % 256 = 0 := by omega
  have typ : w0 q / 256 % 16 = 1 ∨ w0 q / 256 % 16 = 9 ∨
      w0 q / 256 % 16 = 2 := by omega
  have lay : w0 q / 4096 % 16 = choose l 0 1 2 := by omega
  have row : row2752 q = some (SignerLog.Scan.TargetStages.addr (judgeIndex l) p) := by
    cases l with
    | ht2 => exact top_row p rfl tag typ lay one
    | ht1 => exact suffix_row p rfl tag typ lay one
    | ht0 => exact branch_row p rfl tag typ lay one
  exact ⟨permitted_of_some (by omega) row,row⟩

private theorem lowerHeaderLow (l : Layer) (j : ℕ) (first level : Word) :
    (LowerFrames.header l j first level).toNat % 65536 =
      4096 * choose l 0 1 2 + 256 * (if j < count l / 2 then 2 else 1) := by
  unfold LowerFrames.header
  by_cases inner : j < count l / 2
  · simp only [if_pos inner]
    rw [BitVec.or_comm _ (choose l _ _ _), ← BitVec.or_assoc,
      dropHigh _ _ 28 (by decide), dropHigh _ _ 16 (by decide)]
    cases l <;> rfl
  · simp only [if_neg inner]
    rw [BitVec.or_comm, dropHigh _ _ 16 (by decide)]
    cases l <;> rfl

private theorem tipHeaderLow (l : Layer) (I : Inputs) (H : Heap) :
    (tipHeaderH l I H).toNat % 65536 =
      4096 * choose l 0 1 2 + 256 * (if H.active < count l / 2 then 2 else 1) := by
  rw [tipHeaderH, dropHigh _ _ 42 (by decide), dropHigh _ _ 41 (by decide),
    dropHigh _ _ 40 (by decide), dropHigh _ _ 33 (by decide), lowerHeaderLow]

private theorem tipLow {l : Layer} {H : Heap} (I : Inputs)
    (leaf : count l / 2 ≤ H.active) :
    (tipHeaderH l I H).toNat % 65536 = 4096 * choose l 0 1 2 + 256*1 := by
  rw [tipHeaderLow, if_neg (Nat.not_lt.mpr leaf)]

private theorem extraLow (x : Word) (d : ℕ) (small : d ≤ 2)
    (low : x.toNat % 65536 = 4096*d + 256*1) :
    (Tip.tag x).toNat % 65536 = 4096*d + 256*9 := by
  rw [Tip.tag,BitVec.toNat_add,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,show (2048 : Word).toNat = 2048 by rfl]
  omega

/-- A genuinely row-labelled query, with the installed permission proof. -/
def HeapRows (p : Place) (l : Layer) (qs : List Query) : Prop :=
  ∀ q ∈ qs, permitted (SignerLog.Scan.TargetStages.addr (judgeIndex l) p) q ∧
    row2752 q = some (SignerLog.Scan.TargetStages.addr (judgeIndex l) p)

theorem HeapRows.allowed {p : Place} {l : Layer} {qs : List Query} (rows : HeapRows p l qs) :
    heapAllowed p l qs :=
  fun q hq => (rows q hq).1

theorem HeapRows.append {p : Place} {l : Layer} {qs rs : List Query}
    (left : HeapRows p l qs) (right : HeapRows p l rs) : HeapRows p l (qs ++ rs) := by
  intro q hq
  exact (List.mem_append.mp hq).elim (left q) (right q)

theorem phaseRows (p : Place) (l : Layer) (I : Inputs) (h : Hash)
    (c : Config) (s : MachineState)
    (tree : I.tree.toNat = treeNumber p l)
    (real : PhaseReal l I (RootHit l I) c s) :
    HeapRows p l (queries l I h c) := by
  obtain ⟨H,phase,L⟩ := c
  cases phase with
  | tip =>
    obtain ⟨here,pc,seek⟩ := real
    have leaf := (TipAt.of_case here pc seek).tip
    have low := tipLow I leaf
    have again (r : BitVec 256) :=
      treePacket p l (Tip.words (tipHeaderH l I H) I.tree r) tree 9
        (.inr (.inl rfl)) (extraLow _ _ (by cases l <;> decide) low)
    intro q mem
    rw [queries,tipCallsH,List.mem_cons] at mem
    rcases mem with rfl | rest
    · exact treePacket p l (tipWordsH l I H) tree 1 (.inl rfl) low
    · cases l with
      | ht0 => cases rest
      | ht1 | ht2 =>
        rw [extraH,List.mem_singleton] at rest
        · subst q
          exact again _
        · intro e; cases e
  | matched li ri =>
    change MatchAt l I H s li ri at real
    intro q mem
    rw [queries,List.mem_singleton] at mem
    subst q
    apply treePacket p l (pairWord l I H li ri) tree 2 (.inr (.inr rfl))
    rw [pairWord, lowerHeaderLow, if_pos real.join]
  | _ => intro q mem; cases mem

theorem phaseAllowed (p : Place) (l : Layer) (I : Inputs) (h : Hash)
    (c : Config) (s : MachineState)
    (tree : I.tree.toNat = treeNumber p l)
    (real : PhaseReal l I (RootHit l I) c s) :
    heapAllowed p l (queries l I h c) :=
  (phaseRows p l I h c s tree real).allowed

private theorem extraLowByte (x : Word) (low : x.toNat % 256 = 0) :
    (Tip.tag x).toNat % 256 = 0 := by
  rw [Tip.tag, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show (2048 : Word).toNat = 2048 by rfl]
  omega

private theorem packetLowByte (words : ℕ → Word) (low : (words 0).toNat % 256 = 0) :
    w0 (TopHash.packet words) % 256 = 0 := by
  unfold w0 TopHash.packet
  rw [query_word 1 le_rfl words (by decide)]
  exact low

/-- Every deterministic search query has the non-message packet tag. -/
theorem search_query_low_byte (l : Layer) (I : Inputs) (h : Hash) (c : Config) :
    ∀ q ∈ queries l I h c, w0 q % 256 = 0 := by
  obtain ⟨H,phase,L⟩ := c
  cases phase with
  | tip =>
    have low16 := tipHeaderLow l I H
    have low : (tipHeaderH l I H).toNat % 256 = 0 := by omega
    intro q mem
    rw [queries, tipCallsH, List.mem_cons] at mem
    rcases mem with rfl | rest
    · exact packetLowByte (tipWordsH l I H) low
    · cases l with
      | ht0 => cases rest
      | ht1 | ht2 =>
        rw [extraH, List.mem_singleton] at rest
        subst q
        exact packetLowByte _ (extraLowByte _ low)
  | matched li ri =>
    intro q mem
    rw [queries, List.mem_singleton] at mem
    subst q
    have low := lowerHeaderLow l H.active (LowerFrames.origin l H.active) (LowerFrames.level l H.active)
    exact packetLowByte (pairWord l I H li ri) (by change (LowerFrames.header l _ _ _).toNat % 256 = 0; omega)
  | _ => intro q mem; cases mem

/-- The whole deterministic tree search avoids every scan message. -/
theorem search_trail_off_message (l : Layer) (I : Inputs) (h : Hash) (entry : MachineState)
    (c : Config) (n : ℕ) : ∀ q ∈ trail l I h c n, q ∉ Set.range (message entry) := by
  induction n generalizing c with
  | zero => intro q mem; cases mem
  | succ n ih =>
    intro q mem
    rw [trail, List.mem_append] at mem
    rcases mem with now | later
    · rintro ⟨sa, eq⟩
      have low := search_query_low_byte l I h c q now
      have tag := Uniform2752.GiveUp.LogRows.message_tag entry sa
      rw [eq] at tag
      change w0 q = 3 at tag
      omega
    · exact ih _ q later

#print axioms phaseRows
#print axioms phaseAllowed
#print axioms search_query_low_byte
#print axioms search_trail_off_message
end Alias29.U2752.LogHeap.Logical.Traverse
