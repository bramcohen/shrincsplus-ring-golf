import ReaderBytes2752
import ReaderGrid2752
import Uniform2752FinalPOuterDecoderP
import Alias29ColumnSync

/-! R9 `lastWriter` sign-writer agreement (`Uniform2754WorkerThreeIssueLog.md` §§4–5,
`Uniform2754WorkerThreeDeepRead.md` §5.2, `ReaderSupply2752.signSplitKG_launch`,
`ReaderGrid2752.installedPath2752_gates`).

* `diff_sign_iff`, `not_diff_sign_of_eq`: at any signing state `((Raw.sign m k, es), rel)`,
  `follow` and `(p.machine t).step x` merge release bits identically (`rel j || p.grant es m j`),
  so `¬ Diff` holds if and only if `p.sign` on the merged visible view equals
  `evalWithAnswerFn h (pg .sign (sk, m))`.
* `decoderP_eq_of_usable` (`IssueLog` §5.1 eq. (6)): for every usable failure mask `f`,
  `decoderP P v f A` unifies the `strong` and rare branches to `some A.toFin` when
  `Draw2754P.check P Search.bare v.t A.toFin` and `(Draw2754P.read P A.toFin).1 ∈ K(f)`,
  and `none` otherwise.
* `salt_step_ne`, `ewalk_first_present`, `chosen_eq_of_first_present`,
  `opening_eq_of_first_present` (`IssueLog` §5.2 eq. (8)): when `idx < d.T` (covering both the
  machine walk `2^25` and the posted walk `2^26`), all earlier table lookups `j < idx` return
  `none` and `T (x_idx, m) = some y`, `chosen d r T m = some x_idx` and
  `opening d r T m = some (x_idx, y)`.
* `emitted_pack_eq`: when `Records.Emitted` emits `sig` with `Wire.fields sig = f.emittedFields h`
  and the service payload writer packs `sig_svc` with `Wire.fields sig_svc = f.emittedFields h`,
  `Wire.pack sig_svc = Wire.pack sig`.
* `lastWriter_channel`, `lastWriter_grid`: discharges the `lastWriter` hypothesis of
  `ReaderSupply2752.signSplitKG_launch` and `ReaderGrid2752.installedPath2752_gates` verbatim.
-/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Projection
  (Dig DigTab Starts frame msg opening chosen screened numberOf)
open Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical (decoderP)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Alias29.U2752 (images2752)
open _root_.Alias29.U2752.PathWire (profile)
open _root_.Alias29.U2752.Signer.Scan.Attached.Route (Records)
open _root_.Alias29.U2752.Verifier.Bind (sig_eq_of_fields)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

/-! ### 1. Exact `Diff` characterization at signing steps -/

theorem diff_sign_iff {sz : Sizes} {K : Type}
    (pg : Programs sz) (sk : SecretKey) (h : Hash)
    (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)
    (m : Message) (k : Option (Signature sz) → Raw sz Bool)
    (es : History sz) (rel : K × Coord → Bool) :
    ¬ Diff pg sk h p t x ((Raw.sign m k, es), rel) ↔
      p.sign es m (PublicRun.visible x (fun j => rel j || p.grant es m j)) =
        evalWithAnswerFn h (pg .sign (sk, m)) := by
  unfold Diff
  rw [not_not]
  constructor
  · intro heq
    have hhist : (follow pg sk h p ((Raw.sign m k, es), rel)).1.2 =
        ((p.machine t).step x ((Raw.sign m k, es), rel)).1.2 :=
      congrArg (fun z => z.1.2) heq
    change Event.issue m (evalWithAnswerFn h (pg .sign (sk, m))) :: es =
      Event.issue m (p.sign es m (PublicRun.visible x (fun j => rel j || p.grant es m j))) :: es
      at hhist
    injection hhist with hhead _
    injection hhead with _ hv
    exact hv.symm
  · intro hv
    change ((k (evalWithAnswerFn h (pg .sign (sk, m))),
        Event.issue m (evalWithAnswerFn h (pg .sign (sk, m))) :: es),
        fun j => rel j || p.grant es m j) =
      ((k (p.sign es m (PublicRun.visible x (fun j => rel j || p.grant es m j))),
        Event.issue m (p.sign es m (PublicRun.visible x (fun j => rel j || p.grant es m j))) :: es),
        fun j => rel j || p.grant es m j)
    rw [hv]

theorem not_diff_sign_of_eq {sz : Sizes} {K : Type}
    (pg : Programs sz) (sk : SecretKey) (h : Hash)
    (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)
    {m : Message} {k : Option (Signature sz) → Raw sz Bool}
    {es : History sz} {rel : K × Coord → Bool}
    (heq : p.sign es m (PublicRun.visible x (fun j => rel j || p.grant es m j)) =
      evalWithAnswerFn h (pg .sign (sk, m))) :
    ¬ Diff pg sk h p t x ((Raw.sign m k, es), rel) :=
  (diff_sign_iff pg sk h p t x m k es rel).mpr heq

/-! ### 2. `decoderP` unification on usable failure masks (`IssueLog` §5.1 eq. (6)) -/

theorem check_eq_bare_and_allowed (P : _root_.Alias29.U2754.DigestP.Point)
    (m : Census.Mask (Fin 512)) (t : _root_.Alias29.U2754.DigestP.Carry P)
    (x : _root_.Alias29.U2754.Digest.Answer) :
    Draw2754P.check P m t x =
      (Draw2754P.check P Search.bare t x && decide ((Draw2754P.read P x).1 ∈ m.allowed)) := by
  by_cases hg : _root_.Alias29.U2754.DigestP.good P (_root_.Alias29.U2754.Digest.limbs x)
  · have hb : (_root_.Alias29.U2754.DigestP.layout P ⟨x, hg⟩).1 ∈ Search.bare.allowed :=
      Search.anyPlace _
    simp only [Draw2754P.check, Draw2754P.read, dif_pos hg, hb, true_and]
    by_cases hp : (_root_.Alias29.U2754.DigestP.layout P ⟨x, hg⟩).1 ∈ m.allowed <;>
      by_cases ht :
        (_root_.Alias29.U2754.DigestP.layout P ⟨x, hg⟩).2.2.2.2.1 =
          t (_root_.Alias29.U2754.DigestP.layout P ⟨x, hg⟩).1
            (_root_.Alias29.U2754.DigestP.layout P ⟨x, hg⟩).2.1
            (_root_.Alias29.U2754.DigestP.layout P ⟨x, hg⟩).2.2.1
            (_root_.Alias29.U2754.DigestP.layout P ⟨x, hg⟩).2.2.2.1
            (_root_.Alias29.U2754.DigestP.layout P ⟨x, hg⟩).2.2.2.2.2 <;>
      simp [hp, ht]
  · simp [Draw2754P.check, hg]

/-- `IssueLog` §5.1 eq. (6): on any usable failure mask `f`, `decoderP P v f A` returns
`some A.toFin` iff `A.toFin` passes the bare `Draw2754P` token check and its place lies in
`Census.keep f.leaf f.branch f.suffix f.top`, regardless of whether `f` is `strong` or rare. -/
theorem decoderP_eq_of_usable (P : _root_.Alias29.U2754.DigestP.Point)
    (v : Wide.Scan2754P.Input P)
    (f : CellChoice.Build.KeyTail.Failures)
    (hu : CellChoice.Build.KeyTail.usable f) (A : BitVec 256) :
    decoderP P v f A =
      if (Draw2754P.check P Search.bare v.t A.toFin &&
          decide ((Draw2754P.read P A.toFin).1 ∈
            Census.keep f.leaf f.branch f.suffix f.top)) = true
      then some A.toFin else none := by
  by_cases hs : CellChoice.Build.KeyTail.strong f
  · simp only [decoderP, dif_pos hs, Function.comp_apply, numberOf, screened]
    have hall : (Strong2754P.postedMasked P v f hs).m.allowed =
        Census.keep f.leaf f.branch f.suffix f.top := rfl
    rw [check_eq_bare_and_allowed, hall]
  · simp only [decoderP, dif_neg hs, dif_pos hu, Function.comp_apply, numberOf, screened,
      Wide.Scan2754P.good]
    rfl

/-! ### 3. First present opening in `ewalk` (`IssueLog` §§5.2–5.3 eq. (8)) -/

/-- Distinctness of counter salts `r₀ + j` below `2^92` (in particular for `idx < 2^25`). -/
theorem salt_step_ne (r₀ : Salt) {j idx : ℕ} (hj : j < idx) (hidx : idx < 2^92) :
    r₀ + (j : Salt) ≠ r₀ + (idx : Salt) := by
  intro heq
  have hcast : (j : Salt) = (idx : Salt) := add_left_cancel heq
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (lt_trans hj hidx), Nat.mod_eq_of_lt hidx] at hval
  omega

/-- Inductive step for `ewalk`: if every earlier uncached point `start .. idx - 1` evaluates to
`none` and is distinct from `P.line r₀ idx`, and `(P.line r₀ idx, m)` is uncached with
`V (P.line r₀ idx, m) = some y`, then `ewalk` stops at `some (P.line r₀ idx)`. -/
theorem ewalk_first_present_aux {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
    (P : Prm G D) (m : Msg) (r₀ : G) (V : G × Msg → Option D)
    {idx : ℕ} {y : D}
    (hprev : ∀ j < idx, V (P.line r₀ j, m) = none)
    (hcurr : V (P.line r₀ idx, m) = some y)
    (hdist : ∀ j < idx, P.line r₀ j ≠ P.line r₀ idx) :
    ∀ (k start fuel : ℕ) (cache : G × Msg → Option (Option D)),
      start + k = idx → k < fuel → cache (P.line r₀ idx, m) = none →
      (ewalk P m r₀ V fuel start cache).1 = some (P.line r₀ idx) := by
  intro k
  induction k with
  | zero =>
    intro start fuel cache hsum hlt hcache
    have hst : start = idx := by omega
    subst hst
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp [ewalk, hcache, hcurr]
  | succ k ih =>
    intro start fuel cache hsum hlt hcache
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hst_lt : start < idx := by omega
      simp only [ewalk]
      cases hc : cache (P.line r₀ start, m) with
      | some _ =>
        exact ih (start + 1) fuel' cache (by omega) (by omega) hcache
      | none =>
        rw [hprev start hst_lt]
        have hne : (P.line r₀ idx, m) ≠ (P.line r₀ start, m) := by
          intro heq
          exact hdist start hst_lt (Prod.mk.inj heq).1.symm
        refine ih (start + 1) fuel' _ (by omega) (by omega) ?_
        rw [Function.update_of_ne hne, hcache]

theorem ewalk_first_present {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
    (P : Prm G D) (m : Msg) (r₀ : G) (V : G × Msg → Option D)
    {idx fuel : ℕ} {y : D}
    (hfuel : idx < fuel)
    (hprev : ∀ j < idx, V (P.line r₀ j, m) = none)
    (hcurr : V (P.line r₀ idx, m) = some y)
    (hdist : ∀ j < idx, P.line r₀ j ≠ P.line r₀ idx) :
    (ewalk P m r₀ V fuel 0 (fun _ => none)).1 = some (P.line r₀ idx) :=
  ewalk_first_present_aux P m r₀ V hprev hcurr hdist idx 0 fuel (fun _ => none)
    (Nat.zero_add idx) hfuel rfl

/-- `IssueLog` §5.2 eq. (8), first half (`chosen`): works at any `d.T > idx`
(both candidate `2^25` and posted `2^26`). -/
theorem chosen_eq_of_first_present (d : Dig) (r : Starts) (T : DigTab) (m : Message)
    {idx : ℕ} {y : _root_.Alias29.Digest.Answer}
    (hT_bound : idx < d.T)
    (hprev : ∀ j < idx, T (d.line (r m) j, m) = none)
    (hcurr : T (d.line (r m) idx, m) = some y)
    (hdist : ∀ j < idx, d.line (r m) j ≠ d.line (r m) idx) :
    chosen d r T m = some (d.line (r m) idx) :=
  ewalk_first_present d m (r m) T hT_bound hprev hcurr hdist

/-- `IssueLog` §5.2 eq. (8), second half (`opening`): works at any `d.T > idx`. -/
theorem opening_eq_of_first_present (d : Dig) (r : Starts) (T : DigTab) (m : Message)
    {idx : ℕ} {y : _root_.Alias29.Digest.Answer}
    (hT_bound : idx < d.T)
    (hprev : ∀ j < idx, T (d.line (r m) j, m) = none)
    (hcurr : T (d.line (r m) idx, m) = some y)
    (hdist : ∀ j < idx, d.line (r m) j ≠ d.line (r m) idx) :
    opening d r T m = some (d.line (r m) idx, y) := by
  unfold opening
  rw [chosen_eq_of_first_present d r T m hT_bound hprev hcurr hdist]
  simp [hcurr]

/-- Specialization of `opening_eq_of_first_present` to the linear salt line `r m + j`
for `idx < 2^25` and `2^25 ≤ d.T`. -/
theorem opening_eq_of_salt_line (d : Dig) (r : Starts) (T : DigTab) (m : Message)
    {idx : ℕ} {y : _root_.Alias29.Digest.Answer}
    (hline : ∀ j, d.line (r m) j = r m + (j : Salt))
    (hidx : idx < 2^25) (hdT : 2^25 ≤ d.T)
    (hprev : ∀ j < idx, T (r m + (j : Salt), m) = none)
    (hcurr : T (r m + (idx : Salt), m) = some y) :
    opening d r T m = some (r m + (idx : Salt), y) := by
  have hprev' : ∀ j < idx, T (d.line (r m) j, m) = none := by
    intro j hj; rw [hline j]; exact hprev j hj
  have hcurr' : T (d.line (r m) idx, m) = some y := by
    rw [hline idx]; exact hcurr
  have hdist' : ∀ j < idx, d.line (r m) j ≠ d.line (r m) idx := by
    intro j hj; rw [hline j, hline idx]
    exact salt_step_ne (r m) hj (lt_trans hidx (by decide))
  rw [← hline idx]
  exact opening_eq_of_first_present d r T m (lt_of_lt_of_le hidx hdT) hprev' hcurr' hdist'

/-! ### 4. Emitted 180-field wire agreement and `lastWriter` on `Channel` and `gridService` -/

/-- When an active `images2752` owner emission `f.Emitted h sig v c` and a service signature
record `sig_svc` share the 180 field values `f.emittedFields h`, their packed 2,752-byte
signatures are identical (`readBuffer v 80 2752 = Wire.pack sig_svc`). -/
theorem emitted_pack_eq {s_st d_st old_st v_st : ShrincsGolf.Riscv.MachineState}
    {p_place : _root_.Uniform2752.Digest.Place} {a_dig : BitVec 256} {h : Hash}
    {f_rec : Records p_place a_dig old_st d_st s_st}
    {sig sig_svc : _root_.Alias29.U2752.Wire.Sig2752 (profile p_place)} {cyc : ℕ}
    (hem : f_rec.Emitted h sig v_st cyc)
    (hsvc_fields : _root_.Alias29.U2752.Wire.fields sig_svc = f_rec.emittedFields h) :
    _root_.Alias29.U2752.Wire.pack sig_svc = _root_.Alias29.U2752.Wire.pack sig ∧
      ShrincsGolf.Riscv.readBuffer v_st 80 2752 = _root_.Alias29.U2752.Wire.pack sig_svc := by
  have heq : sig_svc = sig := sig_eq_of_fields (hsvc_fields.trans hem.fields.symm)
  exact ⟨congrArg _root_.Alias29.U2752.Wire.pack heq,
    hem.data.trans (congrArg _root_.Alias29.U2752.Wire.pack heq.symm)⟩

/-- `lastWriter` for `c.service d r T` via `opening_eq_of_salt_line`: at an agreed active sign
step `i < n`, if `m` has first present opening `(r m + idx, y)` with `idx < 2^25 ≤ d.T` and
`c.payload` at `some (r m + idx, y)` emits the honest signature, `¬ Diff` holds at step `i`. -/
theorem lastWriter_channel {sz : Sizes} {K : Type}
    (pg : Programs sz) (sk : SecretKey) (h : Hash)
    (c : Channel sz (K × Coord)) (d : Dig) (r : Starts) (T : DigTab)
    (t : Raw sz Bool) (x : K × Coord → Label)
    (n : ℕ) (Keep : Prop) (InputEvent : ℕ → Prop) (Active : ℕ → Prop)
    (hline : ∀ m j, d.line (r m) j = r m + (j : Salt))
    (hdT : 2^25 ≤ d.T)
    (hw : Keep → ¬ IGen sk (c.service d r T) t x n → (¬ ∃ j < n, InputEvent j) →
      ∀ i < n, real pg sk h (c.service d r T) t i = Run (c.service d r T) t x i →
        ∀ m k es rel,
          Run (c.service d r T) t x i = ((Raw.sign m k, es), rel) → Active i →
          ∃ (idx : ℕ) (y : _root_.Alias29.Digest.Answer),
            idx < 2^25 ∧
            (∀ j < idx, T (r m + (j : Salt), m) = none) ∧
            T (r m + (idx : Salt), m) = some y ∧
            c.payload es m (PublicRun.visible x (fun j => rel j || c.grant es m j))
              (some (r m + (idx : Salt), y)) =
              evalWithAnswerFn h (pg .sign (sk, m))) :
    Keep → ¬ IGen sk (c.service d r T) t x n → (¬ ∃ j < n, InputEvent j) →
      ∀ i < n, real pg sk h (c.service d r T) t i = Run (c.service d r T) t x i →
        IsSign (c.service d r T) t x i → Active i →
        ¬ Diff pg sk h (c.service d r T) t x (Run (c.service d r T) t x i) := by
  intro kp ig ie i hi ag hsig hact
  obtain ⟨m, k, es, rel, hrun⟩ := hsig
  rw [hrun]
  apply not_diff_sign_of_eq
  obtain ⟨idx, y, hidx, hprev, hcurr, hpay⟩ := hw kp ig ie i hi ag m k es rel hrun hact
  have hop := opening_eq_of_salt_line d r T m (hline m) hidx hdT hprev hcurr
  show c.payload es m (PublicRun.visible x (fun j => rel j || c.grant es m j))
    (opening d r T m) = evalWithAnswerFn h (pg .sign (sk, m))
  rw [hop, hpay]

/-- `lastWriter` in the exact grid binder shape of `ReaderGrid2752.installedPath2752_gates`
and `ReaderResidual2752.installedPath2752_gates_pop`: reduces `¬ Diff` on `gridService Δω dω ω`
to field-level 2,752-byte writer agreement at active signing steps. -/
theorem lastWriter_grid {K V Ω₀ : Type} (Us : Ω₀ → Prop) (N : ℕ)
    (Δω : {ω // Us ω} → Deep images2752.sizes K)
    (dω : {ω // Us ω} → Tp N)
    (tω : {ω // Us ω} → Raw images2752.sizes Bool)
    (xω : {ω // Us ω} → K × Coord → Label)
    (G : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ReaderGateOff images2752.sizes K V)
    (Keep : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (Active : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ℕ → Prop)
    (hwriter : ∀ (ω : {ω // Us ω}) (a s : Fin (2^128)),
      Keep ω.1 a s →
      ¬ IGen (key a s) (gridService Δω dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIE Δω dω tω xω G ω a s j) →
      ∀ i < N,
        real (machinePrograms images2752) (key a s) (gridDest Δω dω tω xω G ω a s)
          (gridService Δω dω ω) (tω ω) i =
          Run (gridService Δω dω ω) (tω ω) (xω ω) i →
        ∀ m k es rel,
          Run (gridService Δω dω ω) (tω ω) (xω ω) i = ((Raw.sign m k, es), rel) →
          Active ω a s i →
          ∃ (k_prof : Fin 4)
            (sig_svc sig_real : _root_.Alias29.U2752.Wire.Sig2752 k_prof),
            (Δω ω).sign es m
              (PublicRun.visible (xω ω) (fun j => rel j || (Δω ω).grant es m j)) =
              some (_root_.Alias29.U2752.Wire.pack sig_svc) ∧
            evalWithAnswerFn (gridDest Δω dω tω xω G ω a s)
              (machinePrograms images2752 .sign (key a s, m)) =
              some (_root_.Alias29.U2752.Wire.pack sig_real) ∧
            _root_.Alias29.U2752.Wire.fields sig_svc =
              _root_.Alias29.U2752.Wire.fields sig_real) :
    ∀ (ω : {ω // Us ω}) (a s : Fin (2^128)), Keep ω.1 a s →
      ¬ IGen (key a s) (gridService Δω dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIE Δω dω tω xω G ω a s j) →
      ∀ i < N,
        real (machinePrograms images2752) (key a s) (gridDest Δω dω tω xω G ω a s)
          (gridService Δω dω ω) (tω ω) i =
          Run (gridService Δω dω ω) (tω ω) (xω ω) i →
        IsSign (gridService Δω dω ω) (tω ω) (xω ω) i → Active ω a s i →
        ¬ Diff (machinePrograms images2752) (key a s) (gridDest Δω dω tω xω G ω a s)
          (gridService Δω dω ω) (tω ω) (xω ω)
          (Run (gridService Δω dω ω) (tω ω) (xω ω) i) := by
  intro ω a s kp ig ie i hi ag hsig hact
  obtain ⟨m, k, es, rel, hrun⟩ := hsig
  rw [hrun]
  apply not_diff_sign_of_eq
  obtain ⟨k_prof, sig_svc, sig_real, hsvc, hreal, hfields⟩ :=
    hwriter ω a s kp ig ie i hi ag m k es rel hrun hact
  have hsig_eq : sig_svc = sig_real := sig_eq_of_fields hfields
  subst hsig_eq
  change (Δω ω).sign es m
    (PublicRun.visible (xω ω) (fun j => rel j || (Δω ω).grant es m j)) =
    evalWithAnswerFn (gridDest Δω dω tω xω G ω a s)
      (machinePrograms images2752 .sign (key a s, m))
  rw [hsvc, hreal]

#print axioms diff_sign_iff
#print axioms not_diff_sign_of_eq
#print axioms decoderP_eq_of_usable
#print axioms salt_step_ne
#print axioms ewalk_first_present
#print axioms chosen_eq_of_first_present
#print axioms opening_eq_of_first_present
#print axioms opening_eq_of_salt_line
#print axioms emitted_pack_eq
#print axioms lastWriter_channel
#print axioms lastWriter_grid
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
