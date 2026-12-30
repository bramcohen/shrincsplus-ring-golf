import SignLogRetainedTopChain2752

/-! See SignLogRetainedTopQuery2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.TopChain
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node chainNodeOf startOf)
open PairWrite (Ends)
open Verifier.Reference.Selected (Agree)
variable {h : Hash} {f c j k n st : ℕ} {es : List Node} {X : Node} {Y : PairWrite.Ends}

open Alias29.Images.FieldTree (packHdr0 hiMaskOf nodeHiBit wireF wireFold)
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
open Verifier.Reference.Selected (PlainRun Filled)
open Verifier
open Uniform2752.CountScreen (layer)
open Uniform2753.CountScreen (Row)
variable {Z : Node} {i : Fin 9}

theorem oneBlock {a b : ℕ → BitVec 64} (same : ∀ j < 8, a j = b j) :
    mkQuery 1 le_rfl a = mkQuery 1 le_rfl b := by
  have eq : packWords (8*1) a = packWords (8*1) b := by
    apply BitVec.eq_of_toNat_eq
    rw [packWords_toNat,packWords_toNat]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [same i (Finset.mem_range.mp hi)]
  unfold mkQuery
  rw [eq]

theorem single (f j k : ℕ) (X : Node) :
    wireF 3 0 f j k X = ChainDigit.Address.query ⟨3,0,f,j⟩ k X := by
  apply oneBlock
  intro w hw
  interval_cases w
  · have mask : hiMaskOf [X] = nodeHiBit X := by simp [hiMaskOf]
    change packHdr0 0 0 3 f j k (hiMaskOf [X]) = _
    rw [mask]
    all_goals rfl
  all_goals rfl

theorem triple (f j k : ℕ) (X : Node) (p : Node × Node) :
    wireFold 3 0 f j k X p = FoldRound.Address.query ⟨3,0,f,j⟩ k X p := by
  apply oneBlock
  intro w hw
  interval_cases w
  · have mask : hiMaskOf [X,p.1,p.2] =
        nodeHiBit X + 2 * nodeHiBit p.1 + 4 * nodeHiBit p.2 := by simp [hiMaskOf]; ring
    change packHdr0 0 0 3 f j k (hiMaskOf [X,p.1,p.2]) = _
    rw [mask]
    all_goals rfl
  all_goals rfl

theorem plain (hj : j < 13) (path : SuffixRun (step h f j es) k n X Z) :
    PlainRun h ⟨3,0,f,j⟩ k n X Z := by
  induction n generalizing k X with
  | zero => exact path
  | succ n ih =>
    rw [SuffixRun] at path
    rw [PlainRun]
    have q : step h f j es k X =
        ChainDigit.advance (h (ChainDigit.Address.query ⟨3,0,f,j⟩ k X)) := by
      rw [step,Top.stepQuery,if_pos hj,single]
      all_goals rfl
    rw [q] at path
    exact ih path

theorem pairAt (es : List Node) (i : Fin 9) (hn : n < 42) :
    Top.foldPair es i.val n = Absorb.pair 3 (table es) ((layer 3).schedule i n) := by
  have sched : Top.visits i.val n = (layer 3).schedule i n :=
    Top.visits_eq i ⟨n,hn⟩
  let p := (layer 3).schedule i n
  have left : (if p < 7 then 2*p else 13+2*(p-7)) = PairWrite.used true p := by
    unfold PairWrite.used
    simp only [eq_self_iff_true, true_and]
    split_ifs <;> omega
  have pad : PairWrite.padding true p = true ↔ p = 6 := by
    simp [PairWrite.padding]
  unfold Top.foldPair Absorb.pair
  rw [sched,show PairWrite.oddRow 3 = true from rfl]
  change (table es (if p < 7 then 2*p else 13+2*(p-7)),
    if p = 6 then 0 else table es ((if p < 7 then 2*p else 13+2*(p-7))+1)) =
    (table es (PairWrite.used true p),PairWrite.right (table es) (PairWrite.used true p)
      (PairWrite.padding true p))
  simp only [left,PairWrite.right,pad]

theorem fromPrefix (same : Agree (13+i.val) (table es) Y) (hn : n < 42) :
    Top.foldPair es i.val n = Absorb.pair 3 Y ((layer 3).schedule i n) := by
  have need : PairWrite.need 3 i ≤ 13+i.val := by
    change 13 + 2 * Row.delay i.val ≤ 13+i.val
    unfold Row.delay
    split_ifs <;> omega
  have ready : Agree (PairWrite.need 3 i) (table es) Y :=
    fun j hj => same j (lt_of_lt_of_le hj need)
  exact (pairAt es i hn).trans (ready.pair n)

theorem folded (same : Agree (13+i.val) (table es) Y) (sum : k+n = 42)
    (path : SuffixRun (step h f (13+i.val) es) k n X Z) :
    Filled h 3 i Y ⟨3,0,f,13+i.val⟩ k n X Z := by
  induction n generalizing k X with
  | zero => exact path
  | succ n ih =>
    rw [SuffixRun] at path
    rw [Filled]
    have q : step h f (13+i.val) es k X =
        FoldRound.result (h (Absorb.query 3 i Y ⟨3,0,f,13+i.val⟩ k n X)) := by
      rw [step,Top.stepQuery,if_neg (by omega),show 13+i.val-13 = i.val by omega,
        show 41-k = n by omega,fromPrefix same (by omega),triple]
      all_goals rfl
    rw [q] at path
    exact ih (by omega) path

#print axioms oneBlock
#print axioms single
#print axioms triple
#print axioms plain
#print axioms pairAt
#print axioms fromPrefix
#print axioms folded
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.TopChain
end
