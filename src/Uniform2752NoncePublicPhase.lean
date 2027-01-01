import Uniform2752NonceDirectGate
import SignLogLowerReturnLoop2752
import SignLogLowerReturnPermit2752

/-! Direct public queries through each actual heap phase. See ReaderPublicSearch2752. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open scoped Classical
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.TargetStages (permitted)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open Uniform2752.Digest (Place)

open ShrincsGolfCandidate.S2795.Wire (mkQuery query_word)
open SignerLog.Scan.TargetStages.Packets (w0 w1 top_permitted suffix_permitted branch_permitted)
open Signer.Scan.Attached.Route.LowerCall
open LowerFrames (count choose)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.DirectGate (Direct)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (word_zero)
open Uniform2752.Reader.PM (Away)
open Uniform2752.Reader.PlaceLayers (cls)
open Alias29.U2752.PacketClassifier (classifyWords)
open SignerLog.Scan.TargetStages.Packets (classify_of)

def SearchPublic (q : Query) := Direct q ∧ ∀ z, Away z q
def PublicList (qs : List Query) := ∀ q ∈ qs, SearchPublic q

theorem publicOf {l : Layer} {p : Place} {q : Query}
    (ok : permitted (SignerLog.Scan.TargetStages.addr (judgeIndex l) p) q) (d : Direct q) :
    SearchPublic q := by
  refine ⟨d,?_⟩
  intro z eq
  have ne := ok.2 _ eq
  cases l <;> cases ne

private theorem publicDrop (x y : Word) (n : ℕ) (big : 16 ≤ n) :
    (x ||| (y <<< n)).toNat % 65536 = x.toNat % 65536 := by
  have eq : (x ||| (y <<< n)).setWidth 16 = x.setWidth 16 := by
    ext i hi
    have small : i < n := by omega
    simp [BitVec.getElem_setWidth,BitVec.getElem_shiftLeft,small,
      show ¬ n ≤ i by omega,show i < 64 by omega]
  have out := congrArg BitVec.toNat eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth] at out
  exact out

private theorem treeDirect (l : Layer) (w : ℕ → Word) (k : ℕ)
    (kind : k = 1 ∨ k = 9 ∨ k = 2)
    (low : (w 0).toNat % 65536 = 4096 * choose l 0 1 2 + 256*k) :
    Direct (TopHash.packet w) := by
  let q := TopHash.packet w
  have zero : w0 q = (w 0).toNat := by
    unfold w0 q TopHash.packet
    rw [query_word 1 le_rfl w (by decide)]
  have d : choose l 0 1 2 ≤ (2 : ℕ) := by cases l <;> decide
  have tag : w0 q % 256 = 0 := by omega
  have typ : w0 q / 256 % 16 = 1 ∨ w0 q / 256 % 16 = 9 ∨
      w0 q / 256 % 16 = 2 := by omega
  have one : q.1 = 0 := rfl
  change Direct q
  refine ⟨one,.inr ?_,?_⟩
  · unfold w0 at tag
    rw [word_zero] at tag
    omega
  · unfold cls
    rw [classify_of one (by omega)]
    rcases typ with hk|hk|hk <;> simp [classifyWords,tag,hk] <;> split_ifs <;> rfl

private theorem publicTip {l : Layer} {H : Heap} (I : Inputs)
    (leaf : count l / 2 ≤ H.active) :
    (tipHeaderH l I H).toNat % 65536 = 4096 * choose l 0 1 2 + 256*1 := by
  rw [tipHeaderH,publicDrop _ _ 42 (by decide),publicDrop _ _ 41 (by decide),
    publicDrop _ _ 40 (by decide),publicDrop _ _ 33 (by decide),
    LowerFrames.header,if_neg (Nat.not_lt.mpr leaf),BitVec.or_comm,
    publicDrop _ _ 16 (by decide)]
  cases l <;> rfl

private theorem publicExtra (x : Word) (d : ℕ) (small : d ≤ 2)
    (low : x.toNat % 65536 = 4096*d + 256*1) :
    (Tip.tag x).toNat % 65536 = 4096*d + 256*9 := by
  rw [Tip.tag,BitVec.toNat_add,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,show (2048 : Word).toNat = 2048 by rfl]
  omega

theorem phasePublic (p : Place) (l : Layer) (I : Inputs) (h : Hash)
    (c : Config) (s : MachineState)
    (tree : I.tree.toNat = treeNumber p l)
    (real : PhaseReal l I (RootHit l I) c s) :
    PublicList (queries l I h c) := by
  have ok := phaseAllowed p l I h c s tree real
  suffices all : ∀ q ∈ queries l I h c, Direct q from fun q hq => publicOf (ok q hq) (all q hq)
  obtain ⟨H,phase,L⟩ := c
  cases phase with
  | tip =>
    obtain ⟨here,pc,seek⟩ := real
    have leaf := (TipAt.of_case here pc seek).tip
    have low := publicTip I leaf
    have again (r : BitVec 256) :=
      treeDirect l (Tip.words (tipHeaderH l I H) I.tree r) 9
        (.inr (.inl rfl)) (publicExtra _ _ (by cases l <;> decide) low)
    intro q mem
    rw [queries,tipCallsH,List.mem_cons] at mem
    rcases mem with rfl | rest
    · exact treeDirect l (tipWordsH l I H) 1 (.inl rfl) low
    · cases l with
      | ht0 => cases rest
      | ht1 | ht2 =>
        rw [extraH,List.mem_singleton] at rest
        subst q
        exact again _
  | matched li ri =>
    change MatchAt l I H s li ri at real
    intro q mem
    rw [queries,List.mem_singleton] at mem
    subst q
    apply treeDirect l (pairWord l I H li ri) 2 (.inr (.inr rfl))
    rw [pairWord,LowerFrames.header,if_pos real.join,BitVec.or_comm _ (choose l _ _ _),
      ← BitVec.or_assoc,publicDrop _ _ 28 (by decide),publicDrop _ _ 16 (by decide)]
    cases l <;> rfl
  | _ => intro q mem; cases mem

theorem trailPublic {l : Layer} {I : Inputs} {p : Place} {h : Hash} {s : MachineState}
    {n : ℕ} {c : Config} (tree : I.tree.toNat = treeNumber p l)
    (real : taggedReal l I (fun _ _ => True) c s)
    (early : ∀ m < n, ((succ l I h)^[m] c).phase ≠ .stopped) :
    PublicList (trail l I h c n) := by
  induction n generalizing c s with
  | zero => intro q mem; cases mem
  | succ n ih =>
    obtain ⟨u,_,next,_,_,_⟩ := taggedStep l I h _ c s (books_true l) real.1
      (early 0 (Nat.zero_lt_succ n))
    have smaller : ∀ m < n, ((succ l I h)^[m] (succ l I h c)).phase ≠ .stopped := by
      intro m hm
      rw [← Function.iterate_succ_apply]
      exact early (m+1) (Nat.succ_lt_succ hm)
    intro q mem
    rw [trail] at mem
    exact (List.mem_append.mp mem).elim
      (phasePublic p l I h c s tree real.1.1 q) (ih next smaller q)

#print axioms publicDrop
#print axioms treeDirect
#print axioms publicTip
#print axioms publicExtra
#print axioms publicOf
#print axioms phasePublic
#print axioms trailPublic
end Alias29.U2752.LogHeap.Logical.Traverse
