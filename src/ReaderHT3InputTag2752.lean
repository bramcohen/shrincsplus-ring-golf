import ReaderPaidReceiptCascade2752
import Uniform2752NonceTopTrace
import Uniform2752NoncePaidTrace
import Uniform2752NonceBuilderSchedule
import Uniform2752NonceReplayVisits
import Uniform2752NonceObservedOffer
import Uniform2752NonceBankPay
import Uniform2752NonceOwnerActive
import ReaderWriterReceipt2752

/-! Recover the physical HT3 input list from the exact fitted endpoint replies. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf ShrincsGolf.Riscv OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid PaidKept OrdinaryRows Launch TopBank FirstTrial firstPaidArrived_with_dispatch paidArrived_after_misses scan_steps_le_cycles firstHash HasOffer ReturnedOffer firstSeeksWithRows packed)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (RingCut result)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open Alias29.U2752.LogCap (tailEntry)
open Alias29.U2752.SignerLog.CapIssue (Arrived TypedSig success_at arrived_of_prefix)
open Alias29.U2752.SignerLog.Scan.TargetStages (issued)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Alias29.U2752.Signer.Scan (reply)
open Alias29.U2752.Issued (Halt)
open Alias29.U2752.SignerLog.CapIssue.Writer (from_offer)
open Alias29.U2752.SignerLog.History (im)
open Alias29.U2752.LogCap.BootProof (physicalLaunchGoal)
open Alias29.U2752.Signer.TopTokens (mark)
open Alias29.Contest.SaltWire (index reveal_here reveal_other)
open Uniform2752.Digest (Place pick)
open Alias29.U2752.LogHeap.Logical.Traverse (treeNumber)
open Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (Trial size)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (issuedKey)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count (physicalZeros)
open Alias29.U2752.Top.Mem.SignerHeap (inputLeaves)
open Alias29.Images.FieldTree (Node chainNodeOf startOf)
open Alias29.Images.Tree (htN)
open Alias29.U2754.Images (RawTable)
open Uniform2752.Reader.PlaceLayers
  (allTrees chainL chainsL chainsLs cls cls_step idxL layerLeaves leafL refreshL stepL treesL walkL widthL)
open Uniform2752.Reader.Program (queryList)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior (shift)
open Uniform2752.Reuse.Mask.LogRows (leaves project q_end scanInput stop tau Opp rec0 clearAt ownerCarry)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (CoeffAt Scheduled Listed evalList firstTree leavesEval mixed scheduled trueLeaf)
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
    (_root_.Alias29.U2752.Top.endpoints m).getD k 0 = (m.getD k []).getLastD 0 := by
  induction m generalizing k with
  | nil => cases k <;> rfl
  | cons head tail ih => cases k <;> simp [_root_.Alias29.U2752.Top.endpoints, ih]

private theorem chainNode_project (w : BitVec 256) :
    chainNodeOf w = BitVec.ofNat 129 (project w).val := by
  unfold chainNodeOf project
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow]
  congr 1 <;> omega

private theorem leavesEval_scheduled {raw : RawTable} {H physical : Hash} {sk : SecretKey}
    (coeff : CoeffAt sk raw physical) (sch : Scheduled raw H physical) :
    evalWithAnswerFn physical (_root_.Alias29.U2752.Top.leaves sk) =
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
      _root_.Alias29.U2752.Top.triple (evalWithAnswerFn x (leafL 3 0 f.val co)) = T f)
    (count first : ℕ) (co : List ℕ) (bound : first+count ≤ leaves 3)
    (listed : Listed x (walkL 0 3 0 count first co)) :
    _root_.Alias29.U2752.Top.triples (evalWithAnswerFn x (walkL 0 3 0 count first co)) =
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
    rw [step, _root_.Alias29.U2752.Top.triples, List.map_cons, List.ofFn_succ]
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

theorem inputLeaves_eq_shifted_scanInput (a : Adversary signSub.sizes) (Q : ℕ)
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
      _root_.Alias29.U2752.Top.triple (evalWithAnswerFn x (leafL 3 0 i.val co)) = T i := by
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
    simp only [_root_.Alias29.U2752.Top.triple, getD_endpoints, T]
    exact Prod.ext (digit 0) (Prod.ext (digit 1) (digit 2))
  rw [inputLeaves, leavesEval_scheduled coeff sch]
  have listed : Listed x (walkL 0 3 0 (htN 3) 0 []) :=
    (Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay.treesListed
      x (l := 3) (by decide)).tree (t := 0) (by omega) (by decide)
  exact walk_triples x T leaf (htN 3) 0 [] (by decide) listed

theorem placed_top_triples_eq_scanInput (a : Adversary signSub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords) :
    _root_.Alias29.U2752.Top.triples (evalWithAnswerFn (mixed u.raw (u.placed (bank a Q))) (layerLeaves 0 3 0)) =
      scanInput (tau (bank a Q) 3 0 (shift a Q seed u.posteriorOrdinary)) := by
  have coeff : CoeffAt 0 u.raw (u.placed (bank a Q)) := by
    intro b
    rw [Uniform2752.Reader.PM.UpperWalk.placedAt u (bank a Q) b,
      Uniform2752.Reader.PM.UpperWalk.rawAt]
  have sch : Scheduled u.raw (u.placed (bank a Q)) (u.placed (bank a Q)) := by
    intro q seen k kind
    rfl
  have tags := inputLeaves_eq_shifted_scanInput a Q u seed coeff sch
    (fun i j => undo_placed_endpoint u (bank a Q) 3 0 (by decide) (by decide) i j)
  rw [inputLeaves,leavesEval_scheduled coeff sch] at tags
  exact tags

theorem reached_paid_clear_carry_of_direct (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} {src : ReturnChoice.Source V} {trial : Trial Empty}
    {m : Message} {z : Signature size}
    (reached : src.Reached (domain a Q) trial m z)
    (ref : ∀ q, DirectGate.Direct q → src.hash q = u.reference (bank a Q) q)
    (fixed : DirectGate.Fixed src.menu)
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
  have direct (q : Query) (hq : DirectGate.Direct q) : r.x.h q = u.reference (bank a Q) q := by
    rw [atQ.hash]
    have fit := reached.fit
    obtain ⟨_,_,_,_,_,_,_,f,attached,_,keep⟩ := fit
    exact (DirectGate.read attached keep (bank a Q)
      (show DirectGate.Fixed (f.menu src.menu src.hash) from fixed) hq).trans (ref q hq)
  have tagged := inputLeaves_eq_shifted_scanInput a Q u seed coeff schedule sameTop
  obtain ⟨b₃,initial,carry₃⟩ :=
    top_record_of_launch_of_direct a Q I u seed launch direct tagged
  obtain ⟨b,selected,clear,carry⟩ :=
    paid_receipt_cascade_of_direct a Q I u seed launch cut coeff schedule direct
      (fun l i j => by simpa only [atQ.place] using sameLower l i j) b₃ initial carry₃
  rw [atQ.place] at selected clear carry
  exact ⟨r,b,atQ,trace,kept,rows,selected,clear,carry⟩

theorem reached_paid_clear_carry (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} {src : ReturnChoice.Source V} {trial : Trial Empty}
    {m : Message} {z : Signature size}
    (reached : src.Reached (domain a Q) trial m z)
    (ref : src.hash = u.reference (bank a Q)) (fixed : DirectGate.Fixed src.menu)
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
      (ownerCarry (bank a Q) C (trial.place m z) y).val = (result r.x .ht0).2.2 :=
  reached_paid_clear_carry_of_direct a Q I u seed reached
    (fun q _ => congrFun ref q) fixed pack sameTop sameLower

private theorem firstHash_unchanged (sk : SecretKey) (m : Message) (h : Hash) :
    firstHash sk m h (h (index (tailEntry sk m) h 0)) = h := by
  funext q
  by_cases same : q = index (tailEntry sk m) h 0
  · subst q
    exact reveal_here _ _ _ _
  · exact reveal_other _ same

structure FirstShotMeter (x : Paid) (w : MachineState) : Prop where
  origin : x.old = x.v
  dispatch : ∃ n c, Steps im (reply x.old x.a) n c x.t ∧ c ≤ 413
  launch : ∃ n c, Steps im x.t n c w ∧ n ≤ 5833

private theorem ringCut_of_paid_direct_clear (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) (trial : Trial Empty)
    (fit : src.Fits (domain a Q) trial)
    (ref : ∀ q, DirectGate.Direct q → src.hash q = u.reference (bank a Q) q)
    (fixed : DirectGate.Fixed src.menu)
    (pack : src.menu.chainPacket =
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).packet (bank a Q))
    (sameTop : ∀ (i : Fin (leaves 3)) (j : Fin 3),
      let q := q_end 3 0 i j
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).reference
        (bank a Q) q = u.reference (bank a Q) q)
    {x : Paid} (key : x.sk = trial.sk) (sameHash : x.h = trial.h) (banked : TopBank x.old)
    (sameLower : ∀ (l : Layer) (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber x.p l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).reference
        (bank a Q) q = u.reference (bank a Q) q)
    (clear : clearAt (bank a Q) (paidBase (bank a Q) I) x.p
      (shift a Q seed u.posteriorOrdinary)) :
    ∃ (d w v : MachineState) (n c : ℕ),
      Steps im x.t n c w ∧ n ≤ 5833 ∧ Launch x d w ∧ RingCut x d w v ∧
        ReturnChoice.Source.EligiblePaid src.raw src.hash x ∧
        (ownerCarry (bank a Q) (paidBase (bank a Q) I) x.p
          (shift a Q seed u.posteriorOrdinary)).val = (result x .ht0).2.2 := by
  have fitted := fit
  obtain ⟨_,_,coeff,_,_,_,_,f,attach,_,keep⟩ := fitted
  have physicalCoeff : CoeffAt x.sk src.raw x.h := by
    simpa only [key,sameHash] using coeff
  have sch := scheduled attach keep (bank a Q) pack
  have physicalSchedule : Scheduled src.raw src.hash x.h := by
    simpa only [sameHash] using sch
  have direct (q : Query) (hq : DirectGate.Direct q) : x.h q = src.hash q := by
    rw [sameHash]
    exact DirectGate.read attach keep (bank a Q)
      (show DirectGate.Fixed (f.menu src.menu src.hash) from fixed) hq
  have matched (q : Query) (hq : DirectGate.Direct q) : x.h q = u.reference (bank a Q) q :=
    (direct q hq).trans (ref q hq)
  obtain ⟨d,w,n,c,steps,room,_,launch⟩ := physicalLaunchGoal x banked
  have tagged := inputLeaves_eq_shifted_scanInput a Q u seed physicalCoeff physicalSchedule sameTop
  obtain ⟨b₃,initial,target⟩ :=
    top_record_of_launch_of_direct a Q I u seed launch matched tagged
  obtain ⟨_,v,_,cut,carry⟩ :=
    clear_paid_ringCut a Q I u seed launch (.steps steps (.next rfl))
      physicalCoeff physicalSchedule matched sameLower initial target clear
  have leaves := trueLeaf attach keep (bank a Q) coeff pack
  have eligible : ReturnChoice.Source.EligiblePaid src.raw src.hash x := by
    refine ⟨⟨d,w,v,launch,cut⟩,?_,physicalCoeff,physicalSchedule,direct⟩
    rwa [sameHash,key]
  exact ⟨d,w,v,n,c,steps,room,launch,cut,eligible,carry⟩

theorem metered_firstShot_ringCut_of_direct_clear (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) (trial : Trial Empty)
    (fit : src.Fits (domain a Q) trial)
    (ref : ∀ q, DirectGate.Direct q → src.hash q = u.reference (bank a Q) q)
    (fixed : DirectGate.Fixed src.menu)
    (pack : src.menu.chainPacket =
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).packet (bank a Q))
    (sameTop : ∀ (i : Fin (leaves 3)) (j : Fin 3),
      let q := q_end 3 0 i j
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).reference
        (bank a Q) q = u.reference (bank a Q) q)
    (p : Place) (m : Message)
    (sameLower : ∀ (l : Layer) (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber p l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).reference
        (bank a Q) q = u.reference (bank a Q) q)
    (clear : clearAt (bank a Q) (paidBase (bank a Q) I) p
      (shift a Q seed u.posteriorOrdinary)) :
    let word := trial.h (index (tailEntry trial.sk m) trial.h 0)
    pick (mark src.pair) word = some p →
    ∃ (x : Paid) (d w v : MachineState),
      FirstTrial x trial.sk m trial.h src.pair word p ∧ x.h = trial.h ∧
      Launch x d w ∧ RingCut x d w v ∧ ReturnChoice.Source.EligiblePaid src.raw src.hash x ∧
      Arrived x.entry x.h x.t ∧ FirstShotMeter x w ∧
      (ownerCarry (bank a Q) (paidBase (bank a Q) I) p
        (shift a Q seed u.posteriorOrdinary)).val = (result x .ht0).2.2 := by
  intro word picked
  have top := fit.2.2.2.1
  obtain ⟨x,key,msg,hash,roots,i,j,fs,place,digest,banked,paidArrived,origin,dispatch⟩ :=
    firstPaidArrived_with_dispatch m top picked
  have shot : FirstTrial x trial.sk m trial.h src.pair word p :=
    ⟨key,msg,hash,roots,i,j,fs,place,digest,banked⟩
  have sameHash : x.h = trial.h := shot.hash.trans (firstHash_unchanged trial.sk m trial.h)
  obtain ⟨d,w,v,n,c,steps,room,launch,cut,eligible,carry⟩ :=
    ringCut_of_paid_direct_clear a Q I u seed src trial fit ref fixed pack sameTop
      key sameHash banked
      (fun l i j => by simpa only [place] using sameLower l i j)
      (by simpa only [place] using clear)
  exact ⟨x,d,w,v,shot,sameHash,launch,cut,eligible,paidArrived,
    ⟨origin,dispatch,n,c,steps,room⟩,by simpa only [place] using carry⟩

theorem metered_firstShot_ringCut_of_clear (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) (trial : Trial Empty)
    (fit : src.Fits (domain a Q) trial)
    (ref : src.hash = u.reference (bank a Q)) (fixed : DirectGate.Fixed src.menu)
    (pack : src.menu.chainPacket =
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).packet (bank a Q))
    (sameTop : ∀ (i : Fin (leaves 3)) (j : Fin 3),
      let q := q_end 3 0 i j
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).reference
        (bank a Q) q = u.reference (bank a Q) q)
    (p : Place) (m : Message)
    (sameLower : ∀ (l : Layer) (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber p l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).reference
        (bank a Q) q = u.reference (bank a Q) q)
    (clear : clearAt (bank a Q) (paidBase (bank a Q) I) p
      (shift a Q seed u.posteriorOrdinary)) :
    let word := trial.h (index (tailEntry trial.sk m) trial.h 0)
    pick (mark src.pair) word = some p →
    ∃ (x : Paid) (d w v : MachineState),
      FirstTrial x trial.sk m trial.h src.pair word p ∧ x.h = trial.h ∧
      Launch x d w ∧ RingCut x d w v ∧ ReturnChoice.Source.EligiblePaid src.raw src.hash x ∧
      Arrived x.entry x.h x.t ∧ FirstShotMeter x w ∧
      (ownerCarry (bank a Q) (paidBase (bank a Q) I) p
        (shift a Q seed u.posteriorOrdinary)).val = (result x .ht0).2.2 := by
  exact metered_firstShot_ringCut_of_direct_clear a Q I u seed src trial fit
    (fun q _ => congrFun ref q) fixed pack sameTop p m sameLower clear

private theorem placed_source_read_alignment (a : Adversary signSub.sizes) (Q : ℕ)
    {coin : Draw} (u : Snapshot (domain a Q) coin) {V : Type} (src : ReturnChoice.Source V)
    (raw : src.raw = u.raw) (placed : src.hash = u.placed (bank a Q))
    (packet : src.menu.chainPacket = u.packet (bank a Q)) (p : Place) :
    (∀ q, DirectGate.Direct q → src.hash q = u.reference (bank a Q) q) ∧
    src.menu.chainPacket =
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).packet (bank a Q) ∧
    (∀ (i : Fin (leaves 3)) (j : Fin 3),
      let q := q_end 3 0 i j
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).reference
        (bank a Q) q = u.reference (bank a Q) q) ∧
    (∀ (l : Layer) (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber p l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).reference
        (bank a Q) q = u.reference (bank a Q) q) := by
  have direct (q : Query) (hq : DirectGate.Direct q) : src.hash q = u.reference (bank a Q) q := by
    rw [placed]
    exact placed_eq_reference_of_direct u (bank a Q) hq
  have pack : src.menu.chainPacket =
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).packet (bank a Q) := by
    rw [packet,raw,placed]
    exact packet_eq_undo_of_trueReplies u (bank a Q) (u.placed (bank a Q)) (fun _ _ => rfl)
  have bound (l : Layer) : treeNumber p l < treesL (layerNumber l).val := by
    have := p.2.1.isLt
    have := p.2.2.1.isLt
    have := p.2.2.2.isLt
    cases l <;> simp [treeNumber,treesL,layerNumber] <;> omega
  refine ⟨direct,pack,?_,?_⟩
  · intro i j
    rw [raw,placed]
    exact undo_placed_endpoint u (bank a Q) 3 0 (by decide) (by decide) i j
  · intro l i j
    rw [raw,placed]
    exact undo_placed_endpoint u (bank a Q) (layerNumber l).val (treeNumber p l)
      ((layerNumber l).isLt.trans (by decide)) (bound l) i j

theorem metered_firstShot_ringCut_of_placed_clear (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) (trial : Trial Empty)
    (fit : src.Fits (domain a Q) trial)
    (raw : src.raw = u.raw) (placed : src.hash = u.placed (bank a Q))
    (fixed : DirectGate.Fixed src.menu)
    (packet : src.menu.chainPacket = u.packet (bank a Q))
    (p : Place) (m : Message)
    (clear : clearAt (bank a Q) (paidBase (bank a Q) I) p
      (shift a Q seed u.posteriorOrdinary)) :
    let word := trial.h (index (tailEntry trial.sk m) trial.h 0)
    pick (mark src.pair) word = some p →
    ∃ (x : Paid) (d w v : MachineState),
      FirstTrial x trial.sk m trial.h src.pair word p ∧ x.h = trial.h ∧
      Launch x d w ∧ RingCut x d w v ∧ ReturnChoice.Source.EligiblePaid src.raw src.hash x ∧
      Arrived x.entry x.h x.t ∧ FirstShotMeter x w ∧
      (ownerCarry (bank a Q) (paidBase (bank a Q) I) p
        (shift a Q seed u.posteriorOrdinary)).val = (result x .ht0).2.2 := by
  obtain ⟨direct,pack,top,lower⟩ := placed_source_read_alignment a Q u src raw placed packet p
  exact metered_firstShot_ringCut_of_direct_clear a Q I u seed src trial fit direct fixed
    pack top p m lower clear

theorem firstShot_ringCut_of_clear (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) (trial : Trial Empty)
    (fit : src.Fits (domain a Q) trial)
    (ref : src.hash = u.reference (bank a Q)) (fixed : DirectGate.Fixed src.menu)
    (pack : src.menu.chainPacket =
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).packet (bank a Q))
    (sameTop : ∀ (i : Fin (leaves 3)) (j : Fin 3),
      let q := q_end 3 0 i j
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).reference
        (bank a Q) q = u.reference (bank a Q) q)
    (p : Place) (m : Message)
    (sameLower : ∀ (l : Layer) (i : Fin (leaves (layerNumber l).val)) (j : Fin 3),
      let q := q_end (layerNumber l).val (treeNumber p l) i j
      (Uniform2752.Reader.PM.UpperWalk.undo src.raw src.hash (domain a Q)).reference
        (bank a Q) q = u.reference (bank a Q) q)
    (clear : clearAt (bank a Q) (paidBase (bank a Q) I) p
      (shift a Q seed u.posteriorOrdinary)) :
    let word := trial.h (index (tailEntry trial.sk m) trial.h 0)
    pick (mark src.pair) word = some p →
    ∃ (x : Paid) (d w v : MachineState),
      FirstTrial x trial.sk m trial.h src.pair word p ∧ x.h = trial.h ∧
      Launch x d w ∧ RingCut x d w v ∧ ReturnChoice.Source.EligiblePaid src.raw src.hash x ∧
      Arrived x.entry x.h x.t ∧
      (ownerCarry (bank a Q) (paidBase (bank a Q) I) p
        (shift a Q seed u.posteriorOrdinary)).val = (result x .ht0).2.2 := by
  intro word picked
  obtain ⟨x,d,w,v,shot,hash,launch,cut,eligible,arrived,_,carry⟩ :=
    metered_firstShot_ringCut_of_clear a Q I u seed src trial fit ref fixed pack
      sameTop p m sameLower clear picked
  exact ⟨x,d,w,v,shot,hash,launch,cut,eligible,arrived,carry⟩

theorem bounded_offer_of_ringCut_and_activeObservation (a : Adversary signSub.sizes) (Q : ℕ)
    {V : Type} {src : ReturnChoice.Source V} {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (fixed : DirectGate.Fixed src.menu)
    {x : Paid} {d w v : MachineState} (launch : Launch x d w) (cut : RingCut x d w v)
    (sameKey : x.sk = trial.sk) (sameHash : x.h = trial.h)
    (obs : src.ActiveObservation x.p (result x .ht0).2.2) :
    ∃ s t n, ReturnedOffer x s t ∧ Prefix _root_.Alias29.U2752.SignerLog.image x.h ownerStop v t n ∧
      n + 84845 ≤ 700000359 := by
  obtain ⟨b,input,U,e,start,high,ordinary,seen⟩ := obs
  obtain ⟨_,_,_,_,_,_,_,f,attach,_,keep⟩ := fit
  rw [← sameKey] at attach
  rw [← sameHash] at keep
  have examined : ∀ o t i, e.present o t i →
      ExaminedRank (f.menu src.menu src.hash) src.seed src.hash x.p o t i := seen
  have physical := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.activeObserved attach keep (bank a Q)
    (show DirectGate.Fixed (f.menu src.menu src.hash) from fixed) ordinary True.intro examined
  have ready := cut.facts.2.1
  obtain ⟨z,leftStart,rightStart,front,rows⟩ := firstSeeksWithRows launch ready
  obtain ⟨t,j,i,k,left,right,alt⟩ := front.receipts launch ready rows
  rcases alt with ⟨⟨s,n,m,pre,post,count,selected⟩,_,budget,_⟩ |
      ⟨m,_,⟨retry,eq⟩,_⟩
  · exact ⟨s,t,359+(n+m),⟨d,w,v,z,leftStart,rightStart,launch,cut,front,n,m,pre,post,selected⟩,
      front.pre.trans (pre.trans post),by omega⟩
  · subst m
    have no := front.mixedZero
      (g := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused x.p (physicalZeros x.sk x.h x.p) x.h)
      launch rows left.1 retry start high (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedVector _ _).symm
      (fun q pub => _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedSame _ _ (.inl pub))
    unfold _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed at physical
    obtain ⟨n,ok,_⟩ := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.checkedSome physical
    exact (no ⟨n,ok.1⟩).elim

theorem offer_of_ringCut_and_activeObservation (a : Adversary signSub.sizes) (Q : ℕ)
    {V : Type} {src : ReturnChoice.Source V} {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (fixed : DirectGate.Fixed src.menu)
    {x : Paid} {d w v : MachineState} (launch : Launch x d w) (cut : RingCut x d w v)
    (sameKey : x.sk = trial.sk) (sameHash : x.h = trial.h)
    (obs : src.ActiveObservation x.p (result x .ht0).2.2) : HasOffer x := by
  obtain ⟨s,t,_,offer,_,_⟩ :=
    bounded_offer_of_ringCut_and_activeObservation a Q fit fixed launch cut sameKey sameHash obs
  exact ⟨s,t,offer⟩

theorem offer_has_finite_signature_halt {x : Paid} {v t : MachineState}
    (offer : ReturnedOffer x v t) (past : Arrived x.entry x.h x.t) :
    ∃ n (z : Signature size),
      let run := evalWithAnswerFn x.h (Riscv.execute im n x.entry)
      run.exit = .success ∧ readOutput signSub.sizes signSub.layout .sign run.state = z ∧
        _root_.Alias29.U2752.Signer.IssueWire.wire.salt z = x.r := by
  have owner := offer.offer
  obtain ⟨path,typed,_,_,_⟩ := _root_.Alias29.U2752.Signer.Scan.PathWire.Selected.witness owner
  have sig : TypedSig t _ (owner.ok.head.attach path) := typed
  obtain ⟨T,tail,halt,_⟩ := sig.halt x.h
  have before := past.trans offer.arrived
  have reached := before.trans tail
  obtain ⟨_,_,_,_,salt⟩ := from_offer reached halt before owner
  obtain ⟨n,done,state⟩ := success_at reached (fun _ eq => eq ▸ halt)
  exact ⟨n,readOutput signSub.sizes signSub.layout .sign T,done,by rw [state],salt⟩

theorem bounded_halt_of_owner_offer {x : Paid} {u v t : MachineState} {n : ℕ}
    (offer : ReturnedOffer x v t) (past : Arrived x.entry x.h x.t)
    (pre : Prefix _root_.Alias29.U2752.SignerLog.image x.h ownerStop u t n) (room : n + 84845 ≤ 700000359) :
    ∃ T k, Prefix _root_.Alias29.U2752.SignerLog.image x.h ownerStop u T k ∧ k ≤ 700000359 ∧ Halt im T ∧
      _root_.Alias29.U2752.Signer.IssueWire.wire.salt (readOutput signSub.sizes signSub.layout .sign T) =
        x.r := by
  have owner := offer.offer
  obtain ⟨path,⟨l,r,j,ps,fields⟩,_⟩ := _root_.Alias29.U2752.Signer.Scan.PathWire.Selected.witness owner
  have typed : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.Typed t :=
    ⟨l,r,j,ps,_root_.Alias29.U2752.Signer.Scan.PathWire.profile x.p,owner.ok.head.attach path,fields⟩
  obtain ⟨T,k,tail,_,_,issuedT,bound⟩ := packed x.h t typed
  have halt : Halt im T := by
    unfold issued at issuedT
    split at issuedT
    · rename_i fetched
      have regs := of_decide_eq_true issuedT
      exact ⟨fetched,regs.1,regs.2⟩
    · cases issuedT
  have atOwner := past.trans offer.arrived
  have arrived := atOwner.trans (arrived_of_prefix tail)
  obtain ⟨_,_,_,_,salt⟩ := from_offer arrived halt atOwner owner
  exact ⟨T,n+k,pre.trans tail,by omega,halt,salt⟩

#print axioms inputLeaves_eq_shifted_scanInput
#print axioms placed_top_triples_eq_scanInput
#print axioms reached_paid_clear_carry_of_direct
#print axioms reached_paid_clear_carry
#print axioms metered_firstShot_ringCut_of_direct_clear
#print axioms metered_firstShot_ringCut_of_placed_clear
#print axioms metered_firstShot_ringCut_of_clear
#print axioms firstShot_ringCut_of_clear
section ExecutePrefix

open Alias29.U2752.KeygenPath (selfRunUntil selfRunUntil_sim)
open ShrincsGolfCandidate.S2795.Machine.Base (ExecSim)
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_hash)
open Alias29.U2752.Signer.Scan (atHash)
open Alias29.U2752.SignerLog.Scan.TargetStages (startup)
open Alias29.U2752.Issued (QueryAt)

def executeTerminal (image : Image) (h : Hash) (fuel : ℕ) (s : MachineState) :=
  let run := evalWithAnswerFn h (Riscv.execute image fuel s)
  (run.exit, run.state)

theorem executeTerminal_steps {image : Image} {h : Hash} {s t : MachineState} {n c : ℕ}
    (path : Steps image s n c t) (fuel : ℕ) :
    executeTerminal image h (fuel + n) s = executeTerminal image h fuel t := by
  unfold executeTerminal
  rw [path.execute fuel, evalWithAnswerFn_map] <;> rfl

theorem executeTerminal_hash {image : Image} {h : Hash} {s : MachineState} {q : Query}
    (call : QueryAt image q s) (fuel : ℕ) :
    executeTerminal image h (fuel + 1) s =
      executeTerminal image h fuel (writeHash s (h q)) := by
  unfold executeTerminal
  rw [execute_hash fuel call.op call.mode call.valid, evalWithAnswerFn_bind,
    evalWithAnswerFn_map, call.input] <;> rfl

private theorem execSim_same_terminal (run : OracleComp HashSpec Execution) :
    ExecSim (fun e b _ _ => (e.exit, e.state) = (b.exit, b.state)) run run := by
  induction run using OracleComp.inductionOn with
  | pure e => exact .pure rfl
  | query_bind q next ih => exact .query_bind ih

/-- The stopped run consumes the same fuel and reaches the same state in
the ordinary interpreter. -/
theorem execute_through_stopped_run {image : Image} {h : Hash} {stop : MachineState → Prop}
    {s : MachineState} {k fuel : ℕ} (room : k ≤ fuel) :
    let stopped := evalWithAnswerFn h (selfRunUntil image stop k s)
    let whole := evalWithAnswerFn h (Riscv.execute image fuel s)
    let rest := evalWithAnswerFn h (Riscv.execute image (fuel - stopped.2.steps) stopped.1)
    (whole.exit, whole.state) = (rest.exit, rest.state) := by
  let continuation := fun (out : MachineState ×
      ShrincsGolfCandidate.S2795.Machine.Base.ExecCost) =>
    Riscv.execute image (fuel - out.2.steps) out.1
  have lock := selfRunUntil_sim image stop k s
  have simulation :
      ExecSim (fun e b _ _ => (e.exit, e.state) = (b.exit, b.state))
        (Riscv.execute image fuel s) (selfRunUntil image stop k s >>= continuation) := by
    refine lock fuel room continuation _ ?_
    rintro t out cost ⟨rfl, _⟩ _
    exact execSim_same_terminal (continuation (t, cost))
  have terminal := simulation.eval h
  simpa only [evalWithAnswerFn_bind, continuation] using terminal

/-- A stopped prefix transfers to execute with exactly its certified step count. -/
theorem execute_through_prefix {image : Image} {h : Hash} {stop : MachineState → Prop}
    {s t : MachineState} {n : ℕ} (path : Prefix image h stop s t n) (fuel : ℕ) :
    let whole := evalWithAnswerFn h (Riscv.execute image (fuel + n) s)
    let rest := evalWithAnswerFn h (Riscv.execute image fuel t)
    (whole.exit, whole.state) = (rest.exit, rest.state) := by
  let stopped := evalWithAnswerFn h (selfRunUntil image stop n s)
  have atZero := path 0
  simp only [Nat.zero_add] at atZero
  change (stopped.1, stopped.2.steps) = (t, n + 0) at atZero
  have endpoint := Prod.mk.inj atZero
  have terminal := execute_through_stopped_run
    (image := image) (h := h) (stop := stop) (s := s) (k := n) (fuel := fuel + n) (by omega)
  change
    let whole := evalWithAnswerFn h (Riscv.execute image (fuel + n) s)
    let rest := evalWithAnswerFn h (Riscv.execute image (fuel + n - stopped.2.steps) stopped.1)
    (whole.exit, whole.state) = (rest.exit, rest.state) at terminal
  simpa only [endpoint.1, endpoint.2, Nat.add_zero, Nat.add_sub_cancel] using terminal

private theorem execute_to_startup (x : Paid) :
    executeTerminal im x.h CYCLE_LIMIT x.entry =
      executeTerminal im x.h (CYCLE_LIMIT - LogCap.frontSteps x.sk x.m x.h) x.v := by
  have startupState : x.v =
      (evalWithAnswerFn x.h (selfRunUntil im LogCap.scanStop CYCLE_LIMIT x.entry)).1 := by
    unfold Paid.v startup
    rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure] <;> rfl
  rw [startupState]
  exact execute_through_stopped_run (stop := LogCap.scanStop) (k := CYCLE_LIMIT) le_rfl

theorem execute_at_paid_after_misses {x : Paid} {n : ℕ}
    (pre : Prefix im x.h (fun _ => False) x.v x.t n) (span : n ≤ 14294188032) :
    ∃ spent ≤ 18710338032,
      executeTerminal im x.h CYCLE_LIMIT x.entry =
        executeTerminal im x.h (CYCLE_LIMIT - spent) x.t := by
  let front := LogCap.frontSteps x.sk x.m x.h
  have frontRoom : front ≤ 4416150000 := x.frontSteps_le
  have total : front+n ≤ 18710338032 := by omega
  have room := total.trans (show 18710338032 ≤ CYCLE_LIMIT by decide +kernel)
  have budget : CYCLE_LIMIT - front = (CYCLE_LIMIT - (front+n)) + n := by omega
  refine ⟨front+n,total,(execute_to_startup x).trans ?_⟩
  change executeTerminal im x.h (CYCLE_LIMIT - front) x.v =
    executeTerminal im x.h (CYCLE_LIMIT - (front+n)) x.t
  rw [budget]
  exact execute_through_prefix pre (CYCLE_LIMIT - (front+n))

theorem execute_at_first_paid {x : Paid} (origin : x.old = x.v)
    (dispatch : ∃ n c, Steps im (reply x.old x.a) n c x.t ∧ c ≤ 413) :
    ∃ spent ≤ 4416150426,
      executeTerminal im x.h CYCLE_LIMIT x.entry =
        executeTerminal im x.h (CYCLE_LIMIT - spent) x.t := by
  obtain ⟨n,c,run,price⟩ := dispatch
  have dispatchSteps := scan_steps_le_cycles run
  let front := LogCap.frontSteps x.sk x.m x.h
  have frontRoom : front ≤ 4416150000 := x.frontSteps_le
  have start : executeTerminal im x.h CYCLE_LIMIT x.entry =
      executeTerminal im x.h (CYCLE_LIMIT - front) x.old := by
    rw [origin]
    exact execute_to_startup x
  let remaining := CYCLE_LIMIT - (front + 13 + n)
  have ceiling : front + 13 + n ≤ 4416150426 := by omega
  have room : front + 13 + n ≤ CYCLE_LIMIT :=
    ceiling.trans (show 4416150426 ≤ CYCLE_LIMIT by decide +kernel)
  have budget : CYCLE_LIMIT - front = ((remaining + n) + 1) + 12 := by
    dsimp only [remaining]
    omega
  have call := LogCap.call x.scan
  have prep := executeTerminal_steps (h := x.h) call.prep ((remaining+n)+1)
  have hash := executeTerminal_hash (h := x.h) call.atHash (remaining+n)
  change executeTerminal im x.h ((remaining+n)+1) (atHash x.old) =
    executeTerminal im x.h (remaining+n) (reply x.old x.a) at hash
  exact ⟨front+13+n,ceiling,(start.trans (by rw [budget]; exact prep)).trans
    (hash.trans (executeTerminal_steps run remaining))⟩

open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (allowance)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (HandedAt)
open ShrincsGolfCandidate.S2795.Machine.Base (execute_halt)

private theorem execute_across_handoff {x : Paid} {d w u s t v z : MachineState}
    {l : Layer} {y target : ℕ} (hand : HandedAt x d w l y u s t target v z) :
    ∃ n ≤ allowance l, ∀ fuel,
      executeTerminal im x.h (fuel+n) u = executeTerminal im x.h fuel v := by
  obtain ⟨k,entry,budget⟩ := hand.search.entry.pre
  obtain ⟨i,search,price⟩ := hand.search.path
  obtain ⟨j,tree,room⟩ := hand.tree
  have path := (entry.trans search).trans tree.path
  exact ⟨k+i+j,by omega,fun fuel => execute_through_prefix path fuel⟩

theorem execute_across_ringCut {x : Paid} {d w v : MachineState} (cut : RingCut x d w v) :
    ∃ n ≤ 2093000913, ∀ fuel,
      executeTerminal im x.h (fuel+n) w = executeTerminal im x.h fuel v := by
  obtain ⟨u,s,t,z,chain,low⟩ := cut
  cases chain with
  | low chain mid =>
    cases chain with
    | mid chain top =>
      cases chain with
      | top _ =>
        obtain ⟨n2,b2,step2⟩ := execute_across_handoff top
        obtain ⟨n1,b1,step1⟩ := execute_across_handoff mid
        obtain ⟨n0,b0,step0⟩ := execute_across_handoff low
        change n2 ≤ 721000000 at b2
        change n1 ≤ 698000567 at b1
        change n0 ≤ 674000346 at b0
        refine ⟨n2+n1+n0,by omega,?_⟩
        intro fuel
        rw [show fuel + (n2+n1+n0) = ((fuel+n0)+n1)+n2 by omega,
          step2 ((fuel+n0)+n1),step1 (fuel+n0),step0 fuel]

theorem paid_output_of_bounded_halt {x : Paid} {d w v T : MachineState}
    {f n k c : ℕ}
    (first : executeTerminal im x.h CYCLE_LIMIT x.entry =
      executeTerminal im x.h (CYCLE_LIMIT - f) x.t)
    (bootRoom : f ≤ 18710338032)
    (launch : Steps im x.t n c w) (launchRoom : n ≤ 5833)
    (cut : RingCut x d w v)
    (tail : Prefix _root_.Alias29.U2752.SignerLog.image x.h ownerStop v T k) (ownerRoom : k ≤ 700000359)
    (halt : Halt im T) :
    (evalWithAnswerFn x.h (signSub.run .sign (x.sk,x.m))).output =
      some (readOutput signSub.sizes signSub.layout .sign T) := by
  obtain ⟨j,upperRoom,upper⟩ := execute_across_ringCut cut
  have enough : f+n+j+k+1 ≤ CYCLE_LIMIT := by
    have limit : 21503345138 ≤ CYCLE_LIMIT := by decide +kernel
    omega
  let fuel := CYCLE_LIMIT - (f+n+j+k)
  have budget : CYCLE_LIMIT - f = ((fuel+k)+j)+n := by
    dsimp only [fuel]
    omega
  have advance := executeTerminal_steps (h := x.h) launch ((fuel+k)+j)
  have suffix : executeTerminal im x.h (fuel+k) v = executeTerminal im x.h fuel T :=
    execute_through_prefix tail fuel
  have endPath := (first.trans (by rw [budget]; exact advance)).trans
    ((upper (fuel+k)).trans suffix)
  have endHalt : executeTerminal im x.h fuel T = (.success,T) := by
    obtain ⟨r,eq⟩ : ∃ r, fuel = r+1 := ⟨fuel-1,by dsimp only [fuel]; omega⟩
    unfold executeTerminal
    rw [eq,execute_halt r halt.op halt.mode,evalWithAnswerFn_pure,if_pos halt.code]
  have terminal := endPath.trans endHalt
  have code : (evalWithAnswerFn x.h (Riscv.execute (signSub.image .sign)
      CYCLE_LIMIT (initialState signSub .sign (x.sk,x.m)))).exit = .success :=
    congrArg Prod.fst terminal
  have state : (evalWithAnswerFn x.h (Riscv.execute (signSub.image .sign)
      CYCLE_LIMIT (initialState signSub .sign (x.sk,x.m)))).state = T :=
    congrArg Prod.snd terminal
  rw [Submission.run_output_of_success signSub x.h .sign (x.sk,x.m) code,state]

theorem first_paid_output_of_bounded_halt {x : Paid} {d w v T : MachineState}
    {f n k c : ℕ}
    (first : executeTerminal im x.h CYCLE_LIMIT x.entry =
      executeTerminal im x.h (CYCLE_LIMIT - f) x.t)
    (bootRoom : f ≤ 4416150426)
    (launch : Steps im x.t n c w) (launchRoom : n ≤ 5833)
    (cut : RingCut x d w v)
    (tail : Prefix _root_.Alias29.U2752.SignerLog.image x.h ownerStop v T k) (ownerRoom : k ≤ 700000359)
    (halt : Halt im T) :
    (evalWithAnswerFn x.h (signSub.run .sign (x.sk,x.m))).output =
      some (readOutput signSub.sizes signSub.layout .sign T) :=
  paid_output_of_bounded_halt first (bootRoom.trans (by decide +kernel))
    launch launchRoom cut tail ownerRoom halt

/-- The active observation of this exact first shot gives the actual signing
output at the original trial key, message, and hash. -/
theorem metered_firstShot_output (a : Adversary signSub.sizes) (Q : ℕ)
    {V : Type} {src : ReturnChoice.Source V} {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (fixed : DirectGate.Fixed src.menu)
    {x : Paid} {d w v : MachineState} {p : Place} {m : Message} {word : BitVec 256}
    (shot : FirstTrial x trial.sk m trial.h src.pair word p) (sameHash : x.h = trial.h)
    (launch : Launch x d w) (cut : RingCut x d w v) (meter : FirstShotMeter x w)
    (past : Arrived x.entry x.h x.t)
    (obs : src.ActiveObservation x.p (result x .ht0).2.2) :
    ∃ sig : Signature size,
      (evalWithAnswerFn trial.h (signSub.run .sign (trial.sk,m))).output = some sig ∧
      _root_.Alias29.U2752.Signer.IssueWire.wire.salt sig = x.r := by
  obtain ⟨_,_,_,offer,path,room⟩ :=
    bounded_offer_of_ringCut_and_activeObservation a Q fit fixed launch cut shot.key sameHash obs
  obtain ⟨T,k,tail,ownerRoom,halt,salt⟩ := bounded_halt_of_owner_offer offer past path room
  obtain ⟨f,bootRoom,first⟩ := execute_at_first_paid meter.origin meter.dispatch
  obtain ⟨n,c,steps,launchRoom⟩ := meter.launch
  have out := first_paid_output_of_bounded_halt first bootRoom steps launchRoom
    cut tail ownerRoom halt
  refine ⟨readOutput signSub.sizes signSub.layout .sign T,?_,salt⟩
  simpa only [shot.key,shot.msg,sameHash] using out

open Uniform2752.GiveUp.Phys (selectPhys)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (selectedPlace)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (programs)
open Alias29.U2752.LogCap (answer saltAt)
open Alias29.Contest (machinePrograms)

private theorem paid_wins_of_signature (a : Adversary signSub.sizes) (Q : ℕ)
    {V : Type} {src : ReturnChoice.Source V} {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial)
    {x : Paid} {p : Place} {sig : Signature size}
    (key : x.sk = trial.sk) (sameHash : x.h = trial.h) (target : x.p = p)
    (live : x.i < 2^25) (active : src.menu.active p)
    (run : (evalWithAnswerFn x.h (signSub.run .sign (x.sk,x.m))).output = some sig)
    (salt : _root_.Alias29.U2752.Signer.IssueWire.wire.salt sig = x.r) :
    src.Wins (domain a Q) p := by
  have selected : selectPhys (mark x.roots) x.fs (answer (tailEntry trial.sk x.m) trial.h x.i) =
      some x.p := by
    simpa only [key,sameHash] using x.selected
  have exactSalt : _root_.Alias29.U2752.Signer.IssueWire.wire.salt sig = saltAt (tailEntry trial.sk x.m) trial.h x.i := by
    simpa only [Paid.r,Paid.entry,key,sameHash] using salt
  have height : trial.P.h = 197 := by rw [fit.1] <;> rfl
  have token : trial.P.T = 75723 := by rw [fit.1] <;> rfl
  have place : trial.place x.m sig = p :=
    (selectedPlace trial height token live selected exactSalt).trans target
  have out : evalWithAnswerFn trial.h (programs .sign (trial.sk,x.m)) = some sig := by
    simpa only [programs,machinePrograms,evalWithAnswerFn_map,key,sameHash] using run
  have kept : trial.kept (trial.place x.m sig) := by
    rw [place,fit.2.1]
    exact active
  exact (src.wins_iff_fitted_signature (domain a Q) p).2
    ⟨trial,x.m,sig,fit,out,kept,place⟩

theorem metered_firstShot_wins (a : Adversary signSub.sizes) (Q : ℕ)
    {V : Type} {src : ReturnChoice.Source V} {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (fixed : DirectGate.Fixed src.menu)
    {x : Paid} {d w v : MachineState} {p : Place} {m : Message} {word : BitVec 256}
    (shot : FirstTrial x trial.sk m trial.h src.pair word p) (sameHash : x.h = trial.h)
    (launch : Launch x d w) (cut : RingCut x d w v) (meter : FirstShotMeter x w)
    (past : Arrived x.entry x.h x.t) (active : src.menu.active p)
    (obs : src.ActiveObservation x.p (result x .ht0).2.2) :
    src.Wins (domain a Q) p := by
  obtain ⟨sig,run,salt⟩ := metered_firstShot_output a Q fit fixed shot sameHash launch cut meter past obs
  have live : x.i < 2^25 := by rw [shot.idx] <;> decide
  have paidRun : (evalWithAnswerFn x.h (signSub.run .sign (x.sk,x.m))).output = some sig := by
    simpa only [sameHash,shot.key,shot.msg] using run
  exact paid_wins_of_signature a Q fit shot.key sameHash shot.place live active paidRun salt

open Short2755.Primary.RootGame.Alias29.External.Projection (msg)

def sourceSaltAt {V : Type} (src : ReturnChoice.Source V) (m : Message) (i : ℕ) :
    Alias29.Contest.SaltWire.Salt :=
  Uniform2752.Loop.nonce (starts src.salt m) (2^25) (2^25-1-i)

def sourcePickAt {V : Type} (src : ReturnChoice.Source V) (m : Message) (i : ℕ) : Option Place :=
  pick (mark src.pair) (src.hash (msg (sourceSaltAt src m i) m))

def sourceFirstSalt {V : Type} (src : ReturnChoice.Source V) (m : Message) :
    Alias29.Contest.SaltWire.Salt := sourceSaltAt src m 0

def sourceFirstPick {V : Type} (src : ReturnChoice.Source V) (m : Message) : Option Place :=
  sourcePickAt src m 0

theorem fitted_saltAt_eq {V : Type} {src : ReturnChoice.Source V}
    {D : Finset Query} {trial : Trial Empty} (fit : src.Fits D trial) (m : Message) (i : ℕ) :
    saltAt (tailEntry trial.sk m) trial.h i = sourceSaltAt src m i := by
  obtain ⟨_,_,_,_,cover,_,_,_,attach,salt,keep⟩ := fit
  have start := starts_eq src.salt salt attach.key_eq keep cover m
  unfold saltAt sourceSaltAt
  rw [← start] <;> rfl

theorem fitted_pickAt_eq {V : Type} {src : ReturnChoice.Source V}
    {D : Finset Query} {trial : Trial Empty} (fit : src.Fits D trial) (m : Message)
    {i : ℕ} (room : i < 2^25) :
    pick (mark src.pair) (trial.h (index (tailEntry trial.sk m) trial.h i)) =
      sourcePickAt src m i := by
  have actual := ReturnChoice.Source.pickAt fit m room
  change pick (mark src.pair) (trial.h (index (tailEntry trial.sk m) trial.h i)) = _ at actual
  simpa only [sourcePickAt,fitted_saltAt_eq fit m i] using actual

theorem fitted_firstPick_eq {V : Type} {src : ReturnChoice.Source V}
    {D : Finset Query} {trial : Trial Empty} (fit : src.Fits D trial) (m : Message) :
    pick (mark src.pair) (trial.h (index (tailEntry trial.sk m) trial.h 0)) =
      sourceFirstPick src m :=
  fitted_pickAt_eq fit m (i := 0) (by decide)

theorem fitted_firstPick_available_iff {V : Type} {src : ReturnChoice.Source V}
    {D : Finset Query} {p : Place} :
    (∃ (trial : Trial Empty) (m : Message), src.Fits D trial ∧
      pick (mark src.pair) (trial.h (index (tailEntry trial.sk m) trial.h 0)) = some p) ↔
    (∃ trial : Trial Empty, src.Fits D trial) ∧ ∃ m, sourceFirstPick src m = some p := by
  constructor
  · rintro ⟨trial,m,fit,hit⟩
    exact ⟨⟨trial,fit⟩,m,(fitted_firstPick_eq fit m).symm.trans hit⟩
  · rintro ⟨⟨trial,fit⟩,m,hit⟩
    exact ⟨trial,m,fit,(fitted_firstPick_eq fit m).trans hit⟩

theorem placed_wins_after_digest_misses (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V) {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial)
    (raw : src.raw = u.raw) (placed : src.hash = u.placed (bank a Q))
    (fixed : DirectGate.Fixed src.menu)
    (packet : src.menu.chainPacket = u.packet (bank a Q))
    (p : Place) (m : Message) (i : ℕ) (live : i < 2^25)
    (prior : ∀ j < i, sourcePickAt src m j = none)
    (hit : sourcePickAt src m i = some p)
    (clear : clearAt (bank a Q) (paidBase (bank a Q) I) p
      (shift a Q seed u.posteriorOrdinary))
    (active : src.menu.active p)
    (observed : ∀ x : Paid, x.p = p → ReturnChoice.Source.EligiblePaid src.raw src.hash x →
      src.ActiveObservation x.p (result x .ht0).2.2) :
    src.Wins (domain a Q) p := by
  have missed (j : ℕ) (hj : j < i) :
      pick (mark src.pair) (answer (tailEntry trial.sk m) trial.h j) = none :=
    (fitted_pickAt_eq fit m (hj.trans live)).trans (prior j hj)
  have paid : pick (mark src.pair) (answer (tailEntry trial.sk m) trial.h i) = some p :=
    (fitted_pickAt_eq fit m live).trans hit
  obtain ⟨x,key,_,hash,_,idx,_,_,place,banked,arrived,k,span,pre⟩ :=
    paidArrived_after_misses m i live fit.2.2.2.1 missed paid
  obtain ⟨direct,pack,top,lower⟩ := placed_source_read_alignment a Q u src raw placed packet p
  obtain ⟨d,w,v,n,c,launchSteps,launchRoom,launch,cut,eligible,_⟩ :=
    ringCut_of_paid_direct_clear a Q I u seed src trial fit direct fixed pack top key hash banked
      (fun l j b => by simpa only [place] using lower l j b)
      (by simpa only [place] using clear)
  obtain ⟨_,_,_,offer,path,room⟩ :=
    bounded_offer_of_ringCut_and_activeObservation a Q fit fixed launch cut key hash
      (observed x place eligible)
  obtain ⟨T,_,tail,ownerRoom,halt,salt⟩ := bounded_halt_of_owner_offer offer arrived path room
  have scanRoom : k ≤ 14294188032 :=
    span.trans (Nat.mul_le_mul_left 426 (show i+1 ≤ 2^25 by omega))
  have exactPrefix : Prefix im x.h (fun _ => False) x.v x.t k := by
    rw [hash]
    exact pre
  obtain ⟨_,bootRoom,initial⟩ := execute_at_paid_after_misses exactPrefix scanRoom
  have run := paid_output_of_bounded_halt initial bootRoom launchSteps launchRoom cut tail ownerRoom halt
  exact paid_wins_of_signature a Q fit key hash place (by rw [idx]; exact live) active run salt

open Alias29.U2752.LogCap.BootProof (installedActualCover)
open Alias29.U2752.SignerLog.Scan.TargetStages (visit)
open Uniform2752.GiveUp.Phys (jobPhys)
open Uniform2752.GiveUp.Phys.LogCapPrefix (gaveUpCap)
open BankHistory (Earlier picked)
open ReturnChoice.Source.ReplayVisits (notBlocked)

theorem signature_of_capped_winner {V : Type} {src : ReturnChoice.Source V}
    {D : Finset Query} {trial : Trial Empty} (fit : src.Fits D trial)
    (m : Message) (i : ℕ) (p : Place)
    (issued : gaveUpCap (jobPhys (mark src.pair) (visit trial.sk m)) m
      (tailEntry trial.sk m) trial.h = false)
    (prior : Earlier trial m src.pair i)
    (hit : picked trial m src.pair i = some p)
    (win : evalWithAnswerFn trial.h (visit trial.sk m (saltAt (tailEntry trial.sk m) trial.h i)
      (answer (tailEntry trial.sk m) trial.h i) p) = Sum.inr ()) :
    ∃ sig : Signature size,
      evalWithAnswerFn trial.h (programs .sign (trial.sk,m)) = some sig ∧
        _root_.Alias29.U2752.Signer.IssueWire.wire.salt sig = sourceSaltAt src m i ∧ trial.place m sig = p := by
  cases out : evalWithAnswerFn trial.h (programs .sign (trial.sk,m)) with
  | none =>
    have absent : (evalWithAnswerFn trial.h (signSub.run .sign (trial.sk,m))).output = none := by
      simpa only [programs,machinePrograms,evalWithAnswerFn_map] using out
    have stopped := (installedActualCover trial.sk m).cover trial.h src.pair fit.2.2.2.1 absent
    exact absurd (issued.symm.trans stopped) (by decide)
  | some sig =>
    obtain ⟨j,_,salt,selected,earlier,x,v,t,key,hash,message,_,_,place,_,offer⟩ :=
      ReturnChoice.Source.winnerOf fit out
    have arrivedVisit :
        evalWithAnswerFn trial.h (visit trial.sk m x.r x.a (trial.place m sig)) = Sum.inr () := by
      have success := offer.visitSuccess
      rwa [key,hash,message,place] at success
    have noCandidate := notBlocked (w := trial) (m := m) hit win
    have noActual := notBlocked (w := trial) (m := m) selected arrivedVisit
    have indexEq : j = i := by
      rcases lt_trichotomy j i with lt | eq | gt
      · exact (noActual (prior j lt _ selected)).elim
      · exact eq
      · exact (noCandidate (earlier i gt p hit)).elim
    subst j
    exact ⟨sig,rfl,salt.trans (fitted_saltAt_eq fit m i),
      Option.some.inj (selected.symm.trans hit)⟩

theorem wins_of_active_capped_winner {V : Type} {src : ReturnChoice.Source V}
    {D : Finset Query} {trial : Trial Empty} (fit : src.Fits D trial)
    (m : Message) (i : ℕ) (p : Place)
    (issued : gaveUpCap (jobPhys (mark src.pair) (visit trial.sk m)) m
      (tailEntry trial.sk m) trial.h = false)
    (prior : Earlier trial m src.pair i)
    (hit : picked trial m src.pair i = some p)
    (win : evalWithAnswerFn trial.h (visit trial.sk m (saltAt (tailEntry trial.sk m) trial.h i)
      (answer (tailEntry trial.sk m) trial.h i) p) = Sum.inr ())
    (active : src.menu.active p) : src.Wins D p := by
  obtain ⟨sig,out,_,place⟩ := signature_of_capped_winner fit m i p issued prior hit win
  have kept : trial.kept (trial.place m sig) := by
    rw [place,fit.2.1]
    exact active
  exact (src.wins_iff_fitted_signature D p).2 ⟨trial,m,sig,fit,out,kept,place⟩

open Alias29.U2752.SignLogCapPotential (Active stopped stopped_of_active)
open Alias29.U2752.SignerLog.Scan.TargetStages (tailLoaded)
open Uniform2752.GiveUp.Phys (selectPhys_some)
open Uniform2752.GiveUp.Phys.LogCapPrefix
  (active_i_lt capDriver gaveUpCap_iff_stopped remFuel remFuel_add_one remFuel_lt)
open Uniform2752.Loop (History)
open Uniform2752.PhysSelect (addrEq)
open Uniform2754.Calls.Digest (Stage)
open BankHistory (Blocked Past)

inductive CappedVisitPrefix (trial : Trial Empty) (m : Message) (pair : Node × Node) :
    ℕ → ℕ → History Place → Prop where
  | start : CappedVisitPrefix trial m pair 0 0 []
  | skip {i j : ℕ} {fs : History Place} (pre : CappedVisitPrefix trial m pair i j fs)
      (live : Active i j)
      (miss : selectPhys (mark pair) fs (answer (tailEntry trial.sk m) trial.h i) = none) :
      CappedVisitPrefix trial m pair (i+1) j fs
  | fail {i j : ℕ} {fs : History Place} {p : Place} (pre : CappedVisitPrefix trial m pair i j fs)
      (live : Active i j)
      (selected : selectPhys (mark pair) fs (answer (tailEntry trial.sk m) trial.h i) = some p)
      (stage : Stage)
      (failed : evalWithAnswerFn trial.h (visit trial.sk m (saltAt (tailEntry trial.sk m) trial.h i)
        (answer (tailEntry trial.sk m) trial.h i) p) = Sum.inl stage)
      (blocked : ∀ q, addrEq stage q p → Blocked trial m pair q) :
      CappedVisitPrefix trial m pair (i+1) (j+1) ((p,stage)::fs)

private theorem capped_visit_step_eq (trial : Trial Empty) (m : Message) (pair : Node × Node)
    {i j : ℕ} (fs : History Place) (active : Active i j) :
    capDriver (jobPhys (mark pair) (visit trial.sk m)) m
        (tailEntry trial.sk m) i j fs trial.h =
      match selectPhys (mark pair) fs (answer (tailEntry trial.sk m) trial.h i) with
      | none => .skip fs
      | some p =>
        match evalWithAnswerFn trial.h (visit trial.sk m (saltAt (tailEntry trial.sk m) trial.h i)
            (answer (tailEntry trial.sk m) trial.h i) p) with
        | .inl stage => .retry ((p,stage)::fs)
        | .inr _ => .issue := by
  have indexBound := active_i_lt active
  change Uniform2752.Loop.step (jobPhys (mark pair) (visit trial.sk m)) m
    (Uniform2752.Loop.baseOf (tailEntry trial.sk m) trial.h) (2^25) trial.h (remFuel i) fs = _
  rw [Uniform2752.Loop.step,
    Uniform2752.Loop.nonce_index (tailLoaded trial.sk m) (by decide) trial.h _ (remFuel_lt indexBound),
    show 2^25 - (remFuel i + 1) = i by rw [remFuel_add_one indexBound]; omega]
  simp only [jobPhys,answer,saltAt]
  cases selectPhys (mark pair) fs (trial.h (index (tailEntry trial.sk m) trial.h i)) with
  | none => rfl
  | some p =>
    dsimp only
    cases evalWithAnswerFn trial.h (visit trial.sk m
      (Uniform2752.Loop.nonce (Uniform2752.Loop.baseOf (tailEntry trial.sk m) trial.h) (2^25)
        (remFuel i)) (trial.h (index (tailEntry trial.sk m) trial.h i)) p) <;> rfl

theorem CappedVisitPrefix.bankHistory {trial : Trial Empty} {m : Message} {pair : Node × Node}
    {i j : ℕ} {fs : History Place} (pre : CappedVisitPrefix trial m pair i j fs) :
    Past trial m pair i fs := by
  induction pre with
  | start => exact BankHistory.start
  | skip _ _ miss ih => exact ih.skip miss
  | fail _ _ selected stage _ blocked ih => exact ih.fail selected stage blocked

theorem CappedVisitPrefix.stopped_eq {trial : Trial Empty} {m : Message} {pair : Node × Node}
    {i j : ℕ} {fs : History Place} (pre : CappedVisitPrefix trial m pair i j fs) :
    let driver := capDriver (jobPhys (mark pair) (visit trial.sk m)) m (tailEntry trial.sk m)
    stopped driver 0 0 [] trial.h = stopped driver i j fs trial.h := by
  intro driver
  induction pre with
  | start => rfl
  | skip _ live miss ih =>
    rw [ih,stopped_of_active driver _ _ live]
    simp only [driver,capped_visit_step_eq trial m pair _ live,miss]
  | fail _ live selected stage failed _ ih =>
    rw [ih,stopped_of_active driver _ _ live]
    simp only [driver,capped_visit_step_eq trial m pair _ live,selected,failed]

theorem CappedVisitPrefix.issues {trial : Trial Empty} {m : Message} {pair : Node × Node}
    {i j : ℕ} {fs : History Place} {p : Place}
    (pre : CappedVisitPrefix trial m pair i j fs) (active : Active i j)
    (selected : selectPhys (mark pair) fs (answer (tailEntry trial.sk m) trial.h i) = some p)
    (win : evalWithAnswerFn trial.h (visit trial.sk m (saltAt (tailEntry trial.sk m) trial.h i)
      (answer (tailEntry trial.sk m) trial.h i) p) = Sum.inr ()) :
    gaveUpCap (jobPhys (mark pair) (visit trial.sk m)) m (tailEntry trial.sk m) trial.h = false := by
  let driver := capDriver (jobPhys (mark pair) (visit trial.sk m)) m (tailEntry trial.sk m)
  have zero : stopped driver i j fs trial.h = 0 := by
    rw [stopped_of_active driver _ _ active]
    simp only [driver,capped_visit_step_eq trial m pair _ active,selected,win]
  apply Bool.eq_false_iff.mpr
  intro gaveUp
  have one := (gaveUpCap_iff_stopped _ _ _ _).mp gaveUp
  change stopped driver 0 0 [] trial.h = 1 at one
  rw [pre.stopped_eq,zero] at one
  norm_num at one

theorem wins_at_capped_visit {V : Type} {src : ReturnChoice.Source V}
    {D : Finset Query} {trial : Trial Empty} (fit : src.Fits D trial)
    {m : Message} {i j : ℕ} {fs : History Place} {p : Place}
    (pre : CappedVisitPrefix trial m src.pair i j fs) (active : Active i j)
    (selected : selectPhys (mark src.pair) fs (answer (tailEntry trial.sk m) trial.h i) = some p)
    (win : evalWithAnswerFn trial.h (visit trial.sk m (saltAt (tailEntry trial.sk m) trial.h i)
      (answer (tailEntry trial.sk m) trial.h i) p) = Sum.inr ())
    (owner : src.menu.active p) : src.Wins D p :=
  wins_of_active_capped_winner fit m i p (pre.issues active selected win) pre.bankHistory.past
    (selectPhys_some selected).1 win owner

open Alias29.U2752.SignerLog.CapIssue (dispatch_banked)
open Alias29.U2752.SignerLog.CapIssue.Writer (from_result live_cut)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (ScanB paidSplit)
open Alias29.U2752.SignerLog.Scan (failedStage)
open Alias29.U2752.LogCap.BootProof (Returned physicalBootGoal topAgreement)

private theorem capped_prefix_of_signing_halt
    (trial : Trial Empty) (m : Message) (pair : Node × Node)
    (height : trial.P.h = 197) (token : trial.P.T = 75723)
    {tree T : MachineState}
    (top : evalWithAnswerFn trial.h (_root_.Alias29.U2752.Top.root _root_.Alias29.U2752.Top.scanFull trial.sk) = some pair)
    (boot : Returned trial.sk m trial.h pair tree)
    (run : Arrived (tailEntry trial.sk m) trial.h T) (halt : Halt im T)
    {sig : Signature size}
    (buf : readOutput signSub.sizes signSub.layout .sign T = sig)
    (fuel : ℕ) {i j : ℕ} {fs : History Place} {s : MachineState}
    (bound : i+fuel = 2^25) (arrive : Arrived (tailEntry trial.sk m) trial.h s)
    (scan : ScanB (tailEntry trial.sk m) tree trial.h (mark pair) fs i j s)
    (pre : CappedVisitPrefix trial m pair i j fs) :
    ∃ (k l : ℕ) (history : History Place),
      CappedVisitPrefix trial m pair k l history ∧ Active k l ∧
        selectPhys (mark pair) history (answer (tailEntry trial.sk m) trial.h k) =
          some (trial.place m sig) ∧
        evalWithAnswerFn trial.h (visit trial.sk m (saltAt (tailEntry trial.sk m) trial.h k)
          (answer (tailEntry trial.sk m) trial.h k) (trial.place m sig)) = Sum.inr () := by
  induction fuel generalizing i j fs s with
  | zero =>
    have live := scan.1.live.2
    omega
  | succ n ih =>
    have hi : i < 2^25 := by omega
    obtain ⟨_,_,u,step,_,route⟩ := dispatch_banked scan
    have here := arrive.scan scan.1 step
    rcases route with ⟨miss,cut⟩ | ⟨p,selected,pay⟩
    · exact ih (by omega) here (live_cut here run halt cut) (.skip pre scan.1.live miss)
    change selectPhys (mark pair) fs (answer (tailEntry trial.sk m) trial.h i) = some p at selected
    obtain ⟨_,_,start,front⟩ := boot.arrivedBank top
    let x : Paid := ⟨trial.sk,m,trial.h,pair,tree,fs,i,j,s,u,p,top,boot,front,start,scan.1,selected,pay⟩
    rcases paidSplit x scan.2 with ⟨row,t,failed,bad⟩ | ⟨v,t,offer⟩
    · have receipt := failed
      obtain ⟨path,back,zero,bank,_⟩ := failed
      obtain ⟨e,again,cut⟩ := back.zero_banked Alias29.U2752.LogCap.installed bank zero
      have atE := (here.trans path).trans again
      have next := live_cut atE run halt cut
      exact ih (i := i+1) (by omega) atE next
        (.fail pre scan.1.live selected (failedStage row) bad
          (fun q eq => ⟨x,row,t,rfl,rfl,rfl,rfl,here,receipt,bad,eq⟩))
    · obtain ⟨_,_,_,_,salt⟩ := from_offer run halt (here.trans offer.arrived) offer.offer
      rw [buf] at salt
      have place := selectedPlace trial height token hi selected salt
      exact ⟨i,j,fs,pre,scan.1.live,by simpa only [place] using selected,
        by simpa only [place] using offer.visitSuccess⟩

def HasCappedVisit {V : Type} (src : ReturnChoice.Source V)
    (D : Finset Query) (p : Place) : Prop :=
      ∃ (trial : Trial Empty) (m : Message) (i j : ℕ) (fs : History Place),
        src.Fits D trial ∧ src.menu.active p ∧ CappedVisitPrefix trial m src.pair i j fs ∧
          Active i j ∧
          selectPhys (mark src.pair) fs (answer (tailEntry trial.sk m) trial.h i) = some p ∧
          evalWithAnswerFn trial.h (visit trial.sk m (saltAt (tailEntry trial.sk m) trial.h i)
            (answer (tailEntry trial.sk m) trial.h i) p) = Sum.inr ()

theorem wins_iff_capped_visit {V : Type} {src : ReturnChoice.Source V}
    {D : Finset Query} {p : Place} :
    src.Wins D p ↔ HasCappedVisit src D p := by
  unfold HasCappedVisit
  constructor
  · rintro ⟨trial,m,sig,reached,place⟩
    have fit := reached.fit
    have height : trial.P.h = 197 := by rw [fit.1] <;> rfl
    have token : trial.P.T = 75723 := by rw [fit.1] <;> rfl
    have top := fit.2.2.2.1
    obtain ⟨T,_,_,_,run,halt,buf,_,_⟩ := from_result physicalBootGoal reached.out
    obtain ⟨tree,boot⟩ := (topAgreement trial.sk m trial.h src.pair top).returned
    obtain ⟨arrive,scan,_,_⟩ := boot.arrivedBank top
    obtain ⟨i,j,fs,pre,live,selected,win⟩ :=
      capped_prefix_of_signing_halt trial m src.pair height token top boot run halt buf
        (2^25) (i := 0) rfl arrive scan .start
    have owner : src.menu.active p := by
      rw [← place,← fit.2.1]
      exact reached.kept
    exact ⟨trial,m,i,j,fs,fit,owner,pre,live,by simpa only [place] using selected,
      by simpa only [place] using win⟩
  · rintro ⟨trial,m,i,j,fs,fit,owner,pre,live,selected,win⟩
    exact wins_at_capped_visit fit pre live selected win owner

theorem wins_has_canonical_pick {V : Type} {src : ReturnChoice.Source V}
    {D : Finset Query} {p : Place} (win : src.Wins D p) :
    ∃ (m : Message) (i : ℕ), i < 2^25 ∧ sourcePickAt src m i = some p := by
  obtain ⟨trial,m,sig,reached,place⟩ := win
  obtain ⟨i,room,_,chosen,_⟩ := ReturnChoice.Source.winnerOf reached.fit reached.out
  have hit : picked trial m src.pair i = some p := by
    simpa only [place] using chosen
  exact ⟨m,i,room,(fitted_pickAt_eq reached.fit m room).symm.trans hit⟩

theorem not_wins_of_no_canonical_pick {V : Type} {src : ReturnChoice.Source V}
    {D : Finset Query} {p : Place}
    (none : ∀ (m : Message) (i : ℕ), i < 2^25 → sourcePickAt src m i ≠ some p) :
    ¬ src.Wins D p := by
  intro win
  obtain ⟨m,i,room,hit⟩ := wins_has_canonical_pick win
  exact none m i room hit

#print axioms wins_has_canonical_pick
#print axioms not_wins_of_no_canonical_pick
#print axioms wins_iff_capped_visit
#print axioms CappedVisitPrefix.bankHistory
#print axioms CappedVisitPrefix.stopped_eq
#print axioms CappedVisitPrefix.issues
#print axioms wins_at_capped_visit
#print axioms fitted_saltAt_eq
#print axioms signature_of_capped_winner
#print axioms wins_of_active_capped_winner
#print axioms placed_wins_after_digest_misses
#print axioms fitted_pickAt_eq
#print axioms fitted_firstPick_eq
#print axioms fitted_firstPick_available_iff
#print axioms metered_firstShot_wins
#print axioms metered_firstShot_output
#print axioms execute_across_ringCut
#print axioms first_paid_output_of_bounded_halt
#print axioms executeTerminal_steps
#print axioms executeTerminal_hash
#print axioms execute_at_first_paid
#print axioms execute_at_paid_after_misses
#print axioms paid_output_of_bounded_halt
#print axioms execute_through_stopped_run
#print axioms execute_through_prefix

/-- RL-12.7. Every active prefix has a banked scan, even with prior failures.
The induction only follows the actual dispatch and the recorded visit results. -/
theorem CappedVisitPrefix.scan {trial : Trial Empty} {m : Message} {pair : Node × Node}
    {i j : ℕ} {fs : History Place} {tree : MachineState}
    (pre : CappedVisitPrefix trial m pair i j fs)
    (top : evalWithAnswerFn trial.h (_root_.Alias29.U2752.Top.root _root_.Alias29.U2752.Top.scanFull trial.sk) = some pair)
    (boot : Returned trial.sk m trial.h pair tree) (live : Active i j) :
    ∃ s, ScanB (tailEntry trial.sk m) tree trial.h (mark pair) fs i j s := by
  induction pre with
  | start =>
    obtain ⟨_,scan,_,_⟩ := boot.arrivedBank top
    exact ⟨_,scan⟩
  | @skip i j fs pre before miss ih =>
    obtain ⟨s,scan⟩ := ih before
    obtain ⟨_,_,u,_,_,route⟩ := dispatch_banked scan
    rcases route with ⟨_,cut⟩ | ⟨p,chosen,_⟩
    · exact ⟨u,Or.resolve_right cut (fun closed => closed.1 live)⟩
    · exact absurd (miss.symm.trans chosen) (by simp)
  | @fail i j fs p pre before selected stage failed blocked ih =>
    obtain ⟨s,scan⟩ := ih before
    obtain ⟨_,_,u,_,_,route⟩ := dispatch_banked scan
    rcases route with ⟨miss,_⟩ | ⟨q,chosen,pay⟩
    · exact absurd (selected.symm.trans miss) (by simp)
    have eq : p = q := Option.some.inj (selected.symm.trans chosen)
    subst q
    obtain ⟨_,_,start,front⟩ := boot.arrivedBank top
    let x : Paid := ⟨trial.sk,m,trial.h,pair,tree,fs,i,j,s,u,p,top,boot,front,start,scan.1,selected,pay⟩
    have outcome : evalWithAnswerFn x.h (visit x.sk x.m x.r x.a x.p) = Sum.inl stage := failed
    rcases paidSplit x scan.2 with ⟨row,t,receipt,bad⟩ | ⟨_,_,offer⟩
    · have same : stage = failedStage row := Sum.inl.inj (outcome.symm.trans bad)
      subst stage
      obtain ⟨_,back,zero,bank,_⟩ := receipt
      obtain ⟨e,_,cut⟩ := back.zero_banked Alias29.U2752.LogCap.installed bank zero
      exact ⟨e,Or.resolve_right cut (fun closed => closed.1 live)⟩
    · exact absurd (outcome.symm.trans offer.visitSuccess) (by simp)

/-- A fitted and selected active caller. No terminal visit result is assumed. -/
def ReachesPaid {V : Type} (src : ReturnChoice.Source V) (D : Finset Query) (p : Place) : Prop :=
  ∃ (trial : Trial Empty) (m : Message) (i j : ℕ) (fs : History Place),
    src.Fits D trial ∧ src.menu.active p ∧ CappedVisitPrefix trial m src.pair i j fs ∧
    Active i j ∧
    selectPhys (mark src.pair) fs (answer (tailEntry trial.sk m) trial.h i) = some p

theorem reachesPaid_of_wins {V : Type} {src : ReturnChoice.Source V}
    {D : Finset Query} {p : Place} (win : src.Wins D p) : ReachesPaid src D p := by
  obtain ⟨trial,m,i,j,fs,fit,owner,pre,live,selected,_⟩ := wins_iff_capped_visit.mp win
  exact ⟨trial,m,i,j,fs,fit,owner,pre,live,selected⟩

/-- Clear measured data and a matched active observation determine the
last visit even when the fitted prefix contains earlier paid failures. -/
theorem placed_wins_of_reachesPaid (a : Adversary signSub.sizes) (Q : ℕ)
    (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (seed : SeedWords)
    {V : Type} (src : ReturnChoice.Source V)
    (raw : src.raw = u.raw) (placed : src.hash = u.placed (bank a Q))
    (fixed : DirectGate.Fixed src.menu)
    (packet : src.menu.chainPacket = u.packet (bank a Q))
    (p : Place)
    (clear : clearAt (bank a Q) (paidBase (bank a Q) I) p
      (shift a Q seed u.posteriorOrdinary))
    (reached : ReachesPaid src (domain a Q) p)
    (observed : src.menu.active p → ∀ x : Paid, x.p = p →
      ReturnChoice.Source.EligiblePaid src.raw src.hash x →
        src.ActiveObservation x.p (result x .ht0).2.2) :
    src.Wins (domain a Q) p := by
  obtain ⟨trial,m,i,j,fs,fit,owner,pre,live,selected⟩ := reached
  have top := fit.2.2.2.1
  obtain ⟨tree,boot⟩ := (topAgreement trial.sk m trial.h src.pair top).returned
  obtain ⟨s,scan⟩ := pre.scan top boot live
  obtain ⟨_,_,t,_,_,route⟩ := dispatch_banked scan
  rcases route with ⟨miss,_⟩ | ⟨q,chosen,pay⟩
  · exact absurd (selected.symm.trans miss) (by simp)
  have eq : p = q := Option.some.inj (selected.symm.trans chosen)
  subst q
  obtain ⟨_,_,start,front⟩ := boot.arrivedBank top
  let x : Paid :=
    ⟨trial.sk,m,trial.h,src.pair,tree,fs,i,j,s,t,p,top,boot,front,start,scan.1,selected,pay⟩
  obtain ⟨direct,pack,upper,lower⟩ := placed_source_read_alignment a Q u src raw placed packet p
  obtain ⟨_,_,_,_,_,_,_,launch,cut,eligible,_⟩ :=
    ringCut_of_paid_direct_clear a Q I u seed src trial fit direct fixed pack upper
      (x := x) rfl rfl scan.2 lower clear
  obtain ⟨_,_,_,offer,_,_⟩ :=
    bounded_offer_of_ringCut_and_activeObservation a Q fit fixed launch cut rfl rfl
      (observed owner x rfl eligible)
  exact wins_at_capped_visit fit pre live selected offer.visitSuccess owner

#print axioms CappedVisitPrefix.scan
#print axioms reachesPaid_of_wins
#print axioms placed_wins_of_reachesPaid

end ExecutePrefix

#print axioms bounded_offer_of_ringCut_and_activeObservation
#print axioms offer_of_ringCut_and_activeObservation
#print axioms bounded_halt_of_owner_offer
#print axioms offer_has_finite_signature_halt

end
end Uniform2752.Reader.Prep.Measure.Snapshot
