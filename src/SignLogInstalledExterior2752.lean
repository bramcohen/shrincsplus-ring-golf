import SignLogCapOrders2752
import SignLogCapTail2752
import SignLogTargetTape2752
import SignLogTargetRate2752

/-! See SignLogInstalledRows2752.md for the fixed exterior reduction. -/
noncomputable section
namespace Alias29.U2752.InstalledRows
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.Shortage (Ans)
open Alias29.Images.FieldTree (Node)
open Alias29.SearchCost (lost)
open Alias29.U2752.OfferClass (packet)
open SignerLog (sub)
open SignerLog.Scan
open SignerLog.Scan.TargetStages (S visit)
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.KeyTreeSep (KeyWord footprint_of_qall qall_root_layer)
open Uniform2752.SignRows (idx Stages)
open Uniform2752.CountScreen (newCT)
open Uniform2752.CapRowBounds (Ncap CappedFirstPass)
open LogRows (Header digit upperDigits drawSplit header payload CapPriced)
open LogRows.Orders (Root CapEvents)
open DirectRows (strictHit matchOffer)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
attribute [local irreducible] footprint seed message

def raw {D : Finset Query} {i : Fin 4} {p : Digest.Place}
    (u : D → Ans) (v : LogRows.R D i.val p → Ans) : Hash :=
  extend D ∅ ((LogRows.place (LogRows.R D i.val p)).install u v)

def Works {D : Finset Query} {i : Fin 4} {p : Digest.Place}
    (h : Header D i p (digit p i) (upperDigits p i))
    (u : D → Ans) (F : Stages ℕ Unit) : Prop :=
  let Z := (drawSplit h.draw).N → Ans
  ∃ (carry : Z → Fin (newCT i.val)) (root : Z → Root) (ovf : Z → Prop),
    CapEvents i root ovf ∧
    ∀ v : LogRows.R D i.val p → Ans,
      let z := ((drawSplit h.draw).equiv v).1
      let g := raw (i := i) (p := p) u v
      (root z).Good i → ¬ ovf z →
      lost (strictHit (carry z)) (matchOffer (carry z))
        (fun j => g (packet i.val (digit p i) (upperDigits p i) (payload j)))
        ((root z).order i) 14 = false →
      ¬ LogRows.localFailure i p F g (extend D ∅ u)

def Installed (sk : SecretKey) (m : Message) : Prop :=
  ∀ (D : Finset Query), LogCapTail.Covers D →
    ∀ (one : ∀ q : Query, q.1 = 0 → q ∈ D)
      (u : D → Ans) (pair : Node × Node),
    evalWithAnswerFn (extend D ∅ u) (Top.root Top.scanFull sk) = some pair →
    ∀ (sa : Salt) (a : BitVec 256) (p : Digest.Place),
    Digest.pick (Signer.TopTokens.mark pair) a = some p →
    ∀ i : Fin 4, LogRows.Reached i p (S sk m sa a) (extend D ∅ u) →
      Works (header (p := p) (i := i) (fun _ => one _ rfl)) u (S sk m sa a)

variable {D : Finset Query} {sk : SecretKey} {m : Message} {i : Fin 4} {p : Digest.Place}
  {u : D → Ans} {pair : Node × Node} {μ : Digest.Mark}

theorem raw_pair (top : evalWithAnswerFn (extend D ∅ u) (Top.root Top.scanFull sk) = some pair)
    (v : LogRows.R D i.val p → Ans) :
    evalWithAnswerFn (raw (i := i) (p := p) u v) (Top.root Top.scanFull sk) = some pair := by
  refine Eq.trans (eval_on_footprint _ ?_) top
  intro q hq
  have key := footprint_of_qall _ _ (qall_root_layer Top.scanFull sk LogCapTail.word_scan) q hq
  apply LogRows.extend_out u v
  intro j e
  exact j.property.2.2 (e.symm ▸ key)

theorem paint_pair (s : MachineState) (fs : Loop.History Digest.Place)
    (w : D → Ans) (ok : evalWithAnswerFn (extend D ∅ u) (LogCapTail.markedLost sk μ) = false) :
    let L := lockedRun s (LogCapTail.C s D)
      (footPhys (LogCapTail.C s D) (LogCapTail.R D)) fs
    ∃ pair, evalWithAnswerFn (extend D ∅ (Refresh.paint L u w))
      (Top.root Top.scanFull sk) = some pair ∧ Signer.TopTokens.mark pair = μ := by
  intro L
  apply LogCapTail.marked_pair
  refine Eq.trans (eval_on_footprint _ ?_) ok
  intro q hq
  have key := footprint_of_qall _ _ (LogCapTail.marked_words sk μ) q hq
  by_cases mem : q ∈ D
  · have keep : (⟨q,mem⟩ : D) ∈ L := Or.inl (Or.inl (Or.inl key))
    simp only [extend,dif_pos mem,Refresh.paintFree L u w keep]
  · simp only [extend,dif_neg mem]

theorem visit_raw (sk : SecretKey) (m : Message) (sa : Salt) (a : BitVec 256)
    (s : MachineState) (n : ℕ) (tape : Fin (2^25) → Ans) (v : LogRows.R D i.val p → Ans) :
    (S sk m sa a).outcome (LogRows.oracleAt s n u tape v) p =
      (S sk m sa a).outcome (raw (i := i) (p := p) u v) p := by
  rw [← Stages.compose_eval,← Stages.compose_eval,← TargetStages.compose]
  refine (TargetStages.off_agree _ _ ?_ (TargetStages.visit_off sk m sa a p)).1
  intro q ok
  let z : RetryPrefix.Env D (2^25) := ((LogRows.place (LogRows.R D i.val p)).install u v,tape)
  apply (Refresh.prefix_visible (by decide) s n z).outside q
  rintro ⟨b,rfl⟩
  exact ok (BitVec.eq_of_toNat_eq (LogRows.message_tag s b))

theorem fail_raw (sk : SecretKey) (m : Message) (s : MachineState) (n : ℕ)
    (x : RetryPrefix.Env D (2^25)) (a : BitVec 256) (v : LogRows.R D i.val p → Ans)
    (bad : LogRows.failed s (S sk m) n x a p i ((LogRows.place (LogRows.R D i.val p)).install u v)) :
    ∃ st, idx st = i.val ∧ (LogRows.fixedStages s (S sk m) n u a).outcome
      (raw (i := i) (p := p) u v) p = Sum.inl st := by
  have off : LogRows.outside D i p (seed s) := fun j => LogRows.noSeedR s _ _ _ j.property
  have same : Loop.baseOf s (extend D ∅ ((LogRows.place (LogRows.R D i.val p)).install u v)) =
      Loop.baseOf s (extend D ∅ u) := by
    unfold Loop.baseOf
    rw [LogRows.extend_out u v off]
  obtain ⟨st,k,stop⟩ := bad
  rw [same] at stop
  refine ⟨st,k,?_⟩
  unfold LogRows.fixedStages
  rw [← visit_raw sk m _ a s n (Function.update x.2 (Refresh.pos (2^25) n) a) v]
  exact stop

#print axioms raw_pair
#print axioms paint_pair
#print axioms visit_raw
#print axioms fail_raw
end Alias29.U2752.InstalledRows
end
