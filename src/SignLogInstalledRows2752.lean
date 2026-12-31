import SignLogInstalledExterior2752

/-! A5r on the switched image from the installed execution supplier.
See SignLogInstalledRows2752.md. -/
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

variable {D : Finset Query} {sk : SecretKey} {m : Message} {i : Fin 4} {p : Digest.Place}
    {u : D → Ans} {pair : Node × Node} {a : BitVec 256}

theorem packet_eq (h : Header D i p (digit p i) (upperDigits p i))
    (s : MachineState) (n : ℕ) (u : D → Ans) (tape : Fin (2^25) → Ans)
    (v : LogRows.R D i.val p → Ans) :
    (fun j => Refresh.prefixHash s n ((LogRows.place (LogRows.R D i.val p)).install u v,tape)
      (packet i.val (digit p i) (upperDigits p i) (payload j))) =
    (fun j => raw (i := i) (p := p) u v
      (packet i.val (digit p i) (upperDigits p i) (payload j))) := by
  funext j
  let z : RetryPrefix.Env D (2^25) := ((LogRows.place (LogRows.R D i.val p)).install u v,tape)
  exact (Refresh.prefix_visible (by decide) s n z).outside _ (h.off s (payload j))

theorem transfer (sk : SecretKey) (m : Message) (cover : LogCapTail.Covers D)
    (s : MachineState) (n : ℕ) (x : RetryPrefix.Env D (2^25)) (a : BitVec 256)
    (u : D → Ans) (v : LogRows.R D i.val p → Ans)
    (bad : LogRows.failed s (S sk m) n x a p i ((LogRows.place (LogRows.R D i.val p)).install u v)) :
    let F := LogRows.fixedStages s (S sk m) n u a
    LogRows.Reached i p F (extend D ∅ u) ∧
    LogRows.localFailure i p F (raw (i := i) (p := p) u v) (extend D ∅ u) := by
  obtain ⟨st,k,stop⟩ := fail_raw sk m s n x a (i := i) (p := p) (u := u) v bad
  let sa := Loop.nonce (Loop.baseOf s (extend D ∅ u)) (2^25) n
  have earlier := LogRows.earlier_of_replay (TargetStages.logReplay sk m s (D := D) cover)
    i p sa a (extend D ∅ u)
  have prior := earlier.prior (t := raw (i := i) (p := p) u v)
    (fun _ off => LogRows.extend_out u v off)
  exact ⟨prior.reached k stop,prior.failure k stop⟩

theorem price (work : Installed sk m) (cover : LogCapTail.Covers D)
    (one : ∀ q : Query, q.1 = 0 → q ∈ D)
    (top : evalWithAnswerFn (extend D ∅ u) (Top.root Top.scanFull sk) = some pair)
    (pick : Digest.pick (Signer.TopTokens.mark pair) a = some p)
    (s : MachineState) (n : ℕ) (x : RetryPrefix.Env D (2^25)) (i : Fin 4) :
    CapPriced (header (p := p) (i := i) (fun _ => one _ rfl)) s n u
      (Function.update x.2 (Refresh.pos (2^25) n) a) (LogRows.failed s (S sk m) n x a p i) := by
  let sa := Loop.nonce (Loop.baseOf s (extend D ∅ u)) (2^25) n
  let tape := Function.update x.2 (Refresh.pos (2^25) n) a
  let h := header (p := p) (i := i) (fun _ => one _ rfl)
  have move := transfer (i := i) (p := p) sk m cover s n x a u
  by_cases reach : LogRows.Reached i p (S sk m sa a) (extend D ∅ u)
  · obtain ⟨carry,root,ovf,events,issue⟩ := work D cover one u pair top sa a p pick i reach
    refine ⟨carry,fun z => ¬ (root z).Good i,ovf,
      fun z => ((root z).order i).length < Ncap i.val,fun z => (root z).order i,
      fun z g _ => (root z).unique i (of_not_not g),events.old,?_,?_,
      fun z g _ => (root z).minimum i (of_not_not g),fun _ _ _ e => le_of_not_gt e,fun v good ok bad => ?_⟩
    · simpa only [not_not] using events.bucket
    · simpa only [not_not] using events.extra
    · rw [packet_eq h s n u tape v]
      apply (show ∀ b : Bool, b ≠ false → b = true by decide)
      intro no
      exact issue v (of_not_not good) ok no (move v bad).2
  · exact LogRows.cap_vacuous fun v bad => reach (move v bad).1

def active (work : Installed sk m) (cover : LogCapTail.Covers D)
    (one : ∀ q : Query, q.1 = 0 → q ∈ D) (μ : Digest.Mark) :
    LogCapTail.ActiveCappedRows sub visit S sk m μ D where
  first i _ fs x _ ready a p sel k _ w := by
    let s := initialState sub .sign (sk,m)
    have pp := paint_pair (sk := sk) (μ := μ) (u := x.1) s fs w ready.2.2
    have top := pp.choose_spec.1
    have mark := pp.choose_spec.2
    have pick : Digest.pick (Signer.TopTokens.mark pp.choose) a = some p := by
      rw [mark]
      exact (selectPhys_some sel).1
    exact (price work cover one top pick s (LogCapPrefix.remFuel i) x k).pass

theorem rows2752 (work : ∀ sk m, Installed sk m) :
    ∀ sk m μ, LogCapTail.HasCappedRows sub visit S sk m μ := by
  intro sk m μ D
  suffices ∀ N : ℕ, 2^64 ≤ N → ∃ E : Finset Query, D ⊆ E ∧ LogCapTail.Covers E ∧
      Nonempty (LogCapTail.ActiveCappedRows sub visit S sk m μ E) from this _ le_rfl
  intro N hN
  let E := D ∪ TargetStages.tableBound N
  have bound : TargetStages.tableBound N ⊆ E := Finset.subset_union_right
  have cover : LogCapTail.Covers E := TargetStages.rateDomain_covers hN bound
  exact ⟨E,Finset.subset_union_left,cover,
    ⟨active (work sk m) cover (TargetStages.rateDomain_one hN bound) μ⟩⟩

#print axioms packet_eq
#print axioms transfer
#print axioms price
#print axioms active
#print axioms rows2752
end Alias29.U2752.InstalledRows
end
