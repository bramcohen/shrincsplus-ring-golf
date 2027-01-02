import ReaderPaidReceiptCascade2752
import Uniform2752NonceTopTrace
import Uniform2752NoncePaidTrace
import Uniform2752NonceBuilderSchedule

/-! Recover the physical HT3 input list from the exact fitted endpoint replies. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf OracleComp
open Alias29.U2752 (Top SignerLog legacy2752)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (PaidKept OrdinaryRows)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (result)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open Alias29.U2752.LogHeap.Logical.Traverse (treeNumber)
open Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (Trial size)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (issuedKey)
open Alias29.U2752.Top.Mem.SignerHeap (inputLeaves)
open Alias29.Images.FieldTree (Node chainNodeOf startOf)
open Alias29.Images.Tree (htN)
open Alias29.U2754.Images (Bank RawTable)
open Uniform2752.Reader.PlaceLayers
  (allTrees chainL chainsL chainsLs cls cls_step idxL layerLeaves leafL refreshL stepL walkL widthL)
open Uniform2752.Reader.Program (queryList)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior (shift)
open Uniform2752.Reuse.Mask.LogRows (leaves project q_end scanInput stop tau Opp rec0 clearAt ownerCarry)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (CoeffAt Scheduled Listed evalList firstTree leavesEval mixed)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3400000

private theorem chain_value_succ (x : Hash) (f d st n : ℕ) (ends : List Node) (X : Node) :
    evalWithAnswerFn x (chainL 3 0 f d ends st (n+1) X) =
      X :: evalWithAnswerFn x (chainL 3 0 f d ends (st+1) n
        (chainNodeOf (x (stepL 3 0 f d st ends X)))) := by
  rw [chainL, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure] <;> rfl

private theorem chain_value_nonempty (x : Hash) (f d st n : ℕ) (ends : List Node) (X : Node) :
    ∃ tl, evalWithAnswerFn x (chainL 3 0 f d ends st n X) = X :: tl := by
  cases n with
  | zero => exact ⟨[],rfl⟩
  | succ n => exact ⟨_,chain_value_succ x f d st n ends X⟩

private theorem chain_terminal_packet (x : Hash) (f d : ℕ) (ends : List Node)
    (hf : f < htN 3) (hd : d < chainsL 3)
    (n st : ℕ) (X : Node) (hwidth : st+n+1 < widthL 3 d)
    (listed : Listed x (chainL 3 0 f d ends st (n+1) X)) :
    ∃ q, q ∈ queryList x (allTrees 0) ∧
      cls q = some (idxL 3 0 f d (st+n)) ∧
      (evalWithAnswerFn x (chainL 3 0 f d ends st (n+1) X)).getLastD 0 = chainNodeOf (x q) := by
  induction n generalizing st X with
  | zero =>
    let q := stepL 3 0 f d st ends X
    rw [chainL] at listed
    refine ⟨q,listed.parts.1 q (by change q ∈ [q]; simp),?_,?_⟩
    · simpa only [q, Nat.add_zero] using
        cls_step 3 0 f d st ends X (by decide) (by decide) hf hd (by omega)
    · rw [chain_value_succ] <;> rfl
  | succ n ih =>
    let Y := chainNodeOf (x (stepL 3 0 f d st ends X))
    rw [chainL] at listed
    have tail : Listed x (chainL 3 0 f d ends (st+1) (n+1) Y) := listed.parts.2.parts.1
    obtain ⟨q,seen,tag,reply⟩ := ih (st+1) Y (by omega) tail
    refine ⟨q,seen,?_,?_⟩
    · simpa only [show st+1+n = st+(n+1) by omega] using tag
    · rw [chain_value_succ]
      change (X :: evalWithAnswerFn x (chainL 3 0 f d ends (st+1) (n+1) Y)).getLastD 0 = _
      obtain ⟨tl,shape⟩ := chain_value_nonempty x f d (st+1) (n+1) ends Y
      rw [shape] at reply ⊢
      exact reply

private theorem digit_terminal_packet (x : Hash) (f : ℕ) (co : List ℕ) (hf : f < htN 3)
    (count d gap : ℕ) (ends : List Node) (hgap : gap < count) (hd : d+gap < chainsL 3)
    (listed : Listed x (chainsLs 3 0 f co count d ends)) :
    ∃ q, q ∈ queryList x (allTrees 0) ∧
      cls q = some (idxL 3 0 f (d+gap) (widthL 3 (d+gap)-2)) ∧
      ((evalWithAnswerFn x (chainsLs 3 0 f co count d ends)).getD gap []).getLastD 0 =
        chainNodeOf (x q) := by
  induction count generalizing d gap ends with
  | zero => omega
  | succ count ih =>
    let chain := chainL 3 0 f d ends 0 (widthL 3 d-1) (startOf co f d)
    let m := evalWithAnswerFn x chain
    have step :
        evalWithAnswerFn x (chainsLs 3 0 f co (count+1) d ends) =
          m :: evalWithAnswerFn x (chainsLs 3 0 f co count (d+1) (ends ++ [m.getLastD 0])) := by
      rw [chainsLs, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure] <;> rfl
    rw [chainsLs] at listed
    rw [step]
    cases gap with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero]
      have width : 1 < widthL 3 d := by unfold widthL; split_ifs <;> omega
      have len : widthL 3 d - 1 = (widthL 3 d-2)+1 := by omega
      have head : Listed x (chainL 3 0 f d ends 0 ((widthL 3 d-2)+1) (startOf co f d)) := by
        rw [← len]
        exact listed.parts.1
      obtain ⟨q,seen,tag,reply⟩ := chain_terminal_packet x f d ends hf (by omega)
        (widthL 3 d-2) 0 (startOf co f d) (by omega) head
      refine ⟨q,seen,by simpa only [Nat.zero_add] using tag,?_⟩
      simpa only [m, chain, len] using reply
    | succ gap =>
      simp only [List.getD_cons_succ, show d+(gap+1) = d+1+gap by omega]
      exact ih (d+1) gap (ends ++ [m.getLastD 0]) (by omega) (by omega) listed.parts.2.parts.1

private theorem getD_endpoints (m : List (List Node)) (k : ℕ) :
    (Top.endpoints m).getD k 0 = (m.getD k []).getLastD 0 := by
  induction m generalizing k with
  | nil => cases k <;> rfl
  | cons head tail ih => cases k <;> simp [Top.endpoints, ih]

private theorem chainNode_project (w : BitVec 256) :
    chainNodeOf w = BitVec.ofNat 129 (project w).val := by
  unfold chainNodeOf project
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow]
  congr 1 <;> omega

private theorem leavesEval_scheduled {raw : RawTable} {H physical : Hash} {sk : SecretKey}
    (coeff : CoeffAt sk raw physical) (sch : Scheduled raw H physical) :
    evalWithAnswerFn physical (Top.leaves sk) =
      evalWithAnswerFn (mixed raw H) (layerLeaves 0 3 0) := by
  rw [leavesEval coeff]
  symm
  apply evalList
  intro q seen
  cases tag : cls q with
  | none => simp [mixed, Uniform2752.Reader.PM.UpperWalk.mix, tag]
  | some k =>
    have eq := sch q (firstTree _ q seen) k tag
    simp [mixed, Uniform2752.Reader.PM.UpperWalk.mix, tag, eq]

private theorem walk_triples (x : Hash) (T : Fin (leaves 3) → Node × Node × Node)
    (leaf : ∀ (f : Fin (leaves 3)) co, Listed x (leafL 3 0 f.val co) →
      Top.triple (evalWithAnswerFn x (leafL 3 0 f.val co)) = T f)
    (count first : ℕ) (co : List ℕ) (bound : first+count ≤ leaves 3)
    (listed : Listed x (walkL 0 3 0 count first co)) :
    Top.triples (evalWithAnswerFn x (walkL 0 3 0 count first co)) =
      List.ofFn (fun i : Fin count => T ⟨first+i.val,by omega⟩) := by
  induction count generalizing first co with
  | zero => rfl
  | succ count ih =>
    let co' := evalWithAnswerFn x (refreshL 0 3 0 first co)
    rw [walkL] at listed
    have head : Listed x (leafL 3 0 first co') := listed.parts.2.parts.1
    have tail : Listed x (walkL 0 3 0 count (first+1) co') := listed.parts.2.parts.2.parts.1
    have h₀ := leaf ⟨first,by omega⟩ co' head
    have h₁ := ih (first+1) co' (by omega) tail
    have step : evalWithAnswerFn x (walkL 0 3 0 (count+1) first co) =
        evalWithAnswerFn x (leafL 3 0 first co') ::
          evalWithAnswerFn x (walkL 0 3 0 count (first+1) co') := by
      simp only [walkL, evalWithAnswerFn_bind, evalWithAnswerFn_pure, co']
    rw [step, Top.triples, List.map_cons, List.ofFn_succ]
    simp only [Fin.val_zero, Nat.add_zero]
    rw [h₀]
    apply congrArg (List.cons (T ⟨first,by omega⟩))
    refine h₁.trans ?_
    apply congrArg List.ofFn
    funext i
    apply congrArg T
    apply Fin.ext
    change first+1+i.val = first+(i.val+1)
    omega

theorem inputLeaves_eq_shifted_scanInput (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {raw : RawTable} {H physical : Hash} {sk : SecretKey}
    (coeff : CoeffAt sk raw physical) (sch : Scheduled raw H physical)
    (same : ∀ (i : Fin (leaves 3)) (j : Fin 3),
      let q := q_end 3 0 i j
      (Uniform2752.Reader.PM.UpperWalk.undo raw H (domain a Q)).reference (bank a Q) q =
        u.reference (bank a Q) q) :
    inputLeaves physical sk = scanInput (tau (bank a Q) 3 0 (shift a Q seed u.posteriorOrdinary)) := by
  let tag := tau (bank a Q) 3 0 (shift a Q seed u.posteriorOrdinary)
  let T (i : Fin (leaves 3)) :=
    (BitVec.ofNat 129 (tag i 0).val, BitVec.ofNat 129 (tag i 1).val, BitVec.ofNat 129 (tag i 2).val)
  let x := mixed raw H
  have leaf (i : Fin (leaves 3)) (co : List ℕ) (listed : Listed x (leafL 3 0 i.val co)) :
      Top.triple (evalWithAnswerFn x (leafL 3 0 i.val co)) = T i := by
    have digit (j : Fin 3) :
        ((evalWithAnswerFn x (leafL 3 0 i.val co)).getD (19+j.val) []).getLastD 0 =
          BitVec.ofNat 129 (tag i j).val := by
      have hf : i.val < htN 3 := i.isLt
      have valid : 19+j.val < chainsL 3 := by
        have := j.isLt
        change 19+j.val < 22
        omega
      obtain ⟨q,seen,kind,node⟩ := digit_terminal_packet x i.val co hf (chainsL 3) 0
        (19+j.val) [] (by omega) (by omega) listed
      have atEnd : cls q = some (endpointClass 3 0 i j) := by
        fin_cases j <;> exact kind
      have reply := scheduled_terminal_of_undo (bank a Q) sch 3 0 (by decide) (by decide)
        i j seen atEnd
      have sameReply : x q = physical q := by
        change mixed raw H q = physical q
        rw [mixed, Uniform2752.Reader.PM.UpperWalk.mix, atEnd, sch q seen _ atEnd] <;> rfl
      change ((evalWithAnswerFn x (leafL 3 0 i.val co)).getD (19+j.val) []).getLastD 0 =
        BitVec.ofNat 129 (tag i j).val
      have repl : x q = shift a Q seed u.posteriorOrdinary (endpoint (bank a Q) 3 0 i j) := by
        rw [sameReply, reply, same i j, shift_endpoint_eq_reference a Q u seed 3 0 (by decide)]
      rw [show ((evalWithAnswerFn x (leafL 3 0 i.val co)).getD (19+j.val) []).getLastD 0 =
        chainNodeOf (x q) from node, repl, chainNode_project]
      rfl
    simp only [Top.triple, getD_endpoints, T]
    exact Prod.ext (digit 0) (Prod.ext (digit 1) (digit 2))
  rw [inputLeaves, leavesEval_scheduled coeff sch]
  have listed : Listed x (walkL 0 3 0 (htN 3) 0 []) :=
    (Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.treesListed
      x (l := 3) (by decide)).tree (t := 0) (by omega) (by decide)
  exact walk_triples x T leaf (htN 3) 0 [] (by decide) listed

theorem reached_paid_clear_carry (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} {src : ReturnChoice.Source V} {trial : Trial Empty}
    {m : Message} {z : Signature size}
    (reached : src.Reached (domain a Q) trial m z)
    (ref : ReaderAgreement src.hash (u.reference (bank a Q))) (fixed : DirectGate.Fixed src.menu)
    (pack : src.menu.chainPacket =
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).packet (bank a Q))
    (sameTop : ∀ (i : Fin (leaves 3)) (j : Fin 3),
      let q := q_end 3 0 i j
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).reference
        (bank a Q) q = u.reference (bank a Q) q)
    (sameLower : ∀ (l : Layer) (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber (trial.place m z) l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).reference
        (bank a Q) q = u.reference (bank a Q) q) :
    let y := shift a Q seed u.posteriorOrdinary
    let C := paidBase (bank a Q) I
    ∃ (r : ReturnChoice.Source.Receipt) (b : Opp 0),
      r.At src trial m (issuedKey trial m z) z ∧ ReturnChoice.Source.Traced r ∧ PaidKept r.x ∧ OrdinaryRows r.x r.a ∧
      rec0 (bank a Q) C (trial.place m z).2 y = some b ∧
      clearAt (bank a Q) C (trial.place m z) y ∧
      (ownerCarry (bank a Q) C (trial.place m z) y).val = (result r.x .ht0).2.2 := by
  intro y C
  obtain ⟨r,atQ,trace,kept,rows⟩ := reached.producePaid
  obtain ⟨co,sch⟩ := reached.builderSetup (bank a Q) pack
  have coeff : CoeffAt r.x.sk src.raw r.x.h := by rwa [atQ.sk, atQ.hash]
  have schedule : Scheduled src.raw src.hash r.x.h := by rwa [atQ.hash]
  obtain ⟨_,_,_,_,_,_,launch,cut,_,_⟩ := r.offer
  have tagged := inputLeaves_eq_shifted_scanInput a Q u seed coeff schedule sameTop
  obtain ⟨b₃,initial,carry₃⟩ :=
    top_record_of_fitted_launch a Q I u seed src reached.fit ref fixed launch atQ.hash tagged
  obtain ⟨b,selected,clear,carry⟩ :=
    paid_receipt_cascade a Q I u seed src reached.fit ref fixed launch cut atQ.hash coeff schedule
      (fun l i j => by simpa only [atQ.place] using sameLower l i j) b₃ initial carry₃
  rw [atQ.place] at selected clear carry
  exact ⟨r,b,atQ,trace,kept,rows,selected,clear,carry⟩

#print axioms inputLeaves_eq_shifted_scanInput
#print axioms reached_paid_clear_carry

end
end Uniform2752.Reader.Prep.Measure.Snapshot
