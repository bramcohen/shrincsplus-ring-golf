import ReaderIssueLog2752
import ReaderGrid2752
import Uniform2752DescentPrefix

/-! R9 `so : StepsOff` verification descent on the 4-family service
(`PlayerDescent2752.md`, `Uniform2752DescentAssembly.StepsOff`,
`ReaderSupply2752.descentK_reader`, `ReaderGrid2752.installedPath2752_gates`).

* `cached_some_mem`, `first_read_of_history`: along any agreed walk
  `∀ i ≤ n, real pg sk h p t i = Run p t x i`, every `Event.read q v ∈ (Run p t x n).1.2` has
  `v = h q` and originates at an earliest uncached public ask step `i₀ < n` with
  `es₀ <:+ (Run p t x n).1.2` and `p.answer es₀ q (PublicRun.visible x rel₀) = h q`.
* `replayCore_grow_of_suffix`, `mem_terminal_of_suffix`: suffix inclusion `es₀ <:+ es` gives
  `Grow` between the `replayCore` digest states (`C_{i₀} ⊆ C*`) and transports helper-closure
  membership `Event.Mem` at `es₀` to `es`.
* The four backwards local-step theorems on `G : ReaderGateOff sz K V` off `InputEvent` and `η`:
  - `localStep_deep`, `localStep_deep_unary`, `localStep_deep_pair` (rows `2..45`):
    recovers `c.2 = gen G.Δ c.1` and `miss G.Δ es₀ c = none` (`G.Δ.avail es₀ = true` on required
    child/next-degree locations);
  - `localStep_quarter` (row-`1` cap quarter pair): recovers `G.Q.Presc r` and
    `G.zavail es₀ (G.Q.zeros r).1 = true ∧ G.zavail es₀ (G.Q.zeros r).2 = true`;
  - `localStep_middle` (rows `0, 1` unary & half pair): recovers a matching candidate
    `c ∈ G.M.cands r` with `G.M.Match r c ∧ ¬ Skipped G.hid es₀ c`;
  - `localStep_upper_chain`, `localStep_upper_fixed` (upper chain & fixed cells): recovers
    `G.U.phys q ∧ G.U.uavail es₀ q = true` on chain cells and `G.U.fixedP q` on non-chain cells.
* `GateDescentTrace`, `stepsAt_of_gate_trace`, `stepsOff_gate`, `stepsOff_grid`: assembles the
  four backwards local steps into `Scan2754P.StepsAt P xsA yA` and discharges `so : StepsOff`
  for `ReaderSupply2752.descentK_reader` and `ReaderGrid2752.installedPath2752_gates` /
  `ReaderResidual2752.installedPath2752_gates_pop`.
-/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig DigTab Starts frame msg)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls.Wire (Ring)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

/-! ### 1. First-read synchronization and prefix helper-closure monotonicity -/

theorem cached_some_mem {sz : Sizes} (q : Query) (v : BitVec 256) (es : History sz)
    (hc : cached q es = some v) : Event.read q v ∈ es := by
  induction es with
  | nil => simp [cached] at hc
  | cons e es ih =>
    cases e with
    | issue _ _ =>
      exact List.mem_cons_of_mem _ (ih hc)
    | read j w =>
      simp only [cached] at hc
      split at hc
      · next hj =>
        subst j
        cases hc
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hc)

/-- Every `Event.read q v` in an agreed `n`-step service history equals `h q` and comes from a
first uncached ask step `i₀ < n` whose history `es₀` is a suffix of `(Run p t x n).1.2`. -/
theorem first_read_of_history {sz : Sizes} {K : Type}
    (pg : Programs sz) (sk : SecretKey) (h : Hash)
    (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)
    {n : ℕ} (ag : ∀ i ≤ n, real pg sk h p t i = Run p t x i)
    {q : Query} {v : BitVec 256} (hmem : Event.read q v ∈ (Run p t x n).1.2) :
    v = h q ∧
    ∃ (i₀ : ℕ) (k₀ : BitVec 256 → Raw sz Bool) (es₀ : History sz) (rel₀ : K × Coord → Bool),
      i₀ < n ∧
      Run p t x i₀ = ((Raw.ask q k₀, es₀), rel₀) ∧
      cached q es₀ = none ∧
      p.answer es₀ q (PublicRun.visible x rel₀) = h q ∧
      es₀ <:+ (Run p t x n).1.2 := by
  induction n with
  | zero =>
    cases hmem
  | succ n ih =>
    have ag_n : ∀ i ≤ n, real pg sk h p t i = Run p t x i := fun i hi => ag i (by omega)
    have hstep_run : Run p t x (n + 1) = (p.machine t).step x (Run p t x n) := rfl
    have hstep_real : real pg sk h p t (n + 1) = follow pg sk h p (real pg sk h p t n) :=
      real_succ pg sk h p t n
    rcases hz : Run p t x n with ⟨⟨sn, esn⟩, reln⟩
    have hreal_n : real pg sk h p t n = ((sn, esn), reln) := (ag n (by omega)).trans hz
    cases sn with
    | done b =>
      have hsame : (Run p t x (n + 1)).1.2 = esn := by
        rw [hstep_run, hz]
        rfl
      rw [hsame] at hmem ⊢
      rw [← hz] at ih
      obtain ⟨hv, i₀, k₀, es₀, rel₀, hi₀, hrun₀, hcn₀, hans₀, hsuf₀⟩ := ih ag_n hmem
      rw [hz] at hsuf₀
      exact ⟨hv, i₀, k₀, es₀, rel₀, by omega, hrun₀, hcn₀, hans₀, hsuf₀⟩
    | sign m k =>
      have hcons : (Run p t x (n + 1)).1.2 =
          Event.issue m (p.sign esn m (PublicRun.visible x (fun j => reln j || p.grant esn m j))) ::
            esn := by
        rw [hstep_run, hz]
        rfl
      rw [hcons] at hmem ⊢
      have hmem_tail : Event.read q v ∈ esn := by
        rcases List.mem_cons.mp hmem with hhead | htail
        · cases hhead
        · exact htail
      have hmem_n : Event.read q v ∈ (Run p t x n).1.2 := by rw [hz]; exact hmem_tail
      obtain ⟨hv, i₀, k₀, es₀, rel₀, hi₀, hrun₀, hcn₀, hans₀, hsuf₀⟩ := ih ag_n hmem_n
      rw [hz] at hsuf₀
      exact ⟨hv, i₀, k₀, es₀, rel₀, by omega, hrun₀, hcn₀, hans₀,
        hsuf₀.trans (List.suffix_cons _ _)⟩
    | ask q' k =>
      have hm : (p.machine t).merge ((Raw.ask q' k, esn), reln) = reln := by
        funext j; change (reln j || false) = reln j; simp
      let r_ans := (cached q' esn).getD (p.answer esn q' (PublicRun.visible x reln))
      have hcons_run : (Run p t x (n + 1)).1.2 = Event.read q' r_ans :: esn := by
        rw [hstep_run, hz]
        unfold PublicRun.step
        rw [hm]
        rfl
      have hcons_real : (real pg sk h p t (n + 1)).1.2 = Event.read q' (h q') :: esn := by
        rw [hstep_real, hreal_n]
        rfl
      have heq_hist : (real pg sk h p t (n + 1)).1.2 = (Run p t x (n + 1)).1.2 :=
        congrArg (fun z => z.1.2) (ag (n + 1) le_rfl)
      rw [hcons_real, hcons_run] at heq_hist
      have hr_eq : r_ans = h q' := by
        injection heq_hist with hhead _
        injection hhead with _ hv'
        exact hv'.symm
      rw [hcons_run] at hmem ⊢
      rcases List.mem_cons.mp hmem with hhead | htail
      · injection hhead with hqq hvv
        subst q'
        have hv_eq : v = h q := hvv.trans hr_eq
        cases hc : cached q esn with
        | none =>
          have hans : p.answer esn q (PublicRun.visible x reln) = h q := by
            dsimp only [r_ans] at hr_eq
            rw [hc, Option.getD_none] at hr_eq
            exact hr_eq
          exact ⟨hv_eq, n, k, esn, reln, by omega, hz, hc, hans, List.suffix_cons _ _⟩
        | some v' =>
          have hmem_v' : Event.read q v' ∈ (Run p t x n).1.2 := by
            rw [hz]; exact cached_some_mem q v' esn hc
          obtain ⟨hv', i₀, k₀, es₀, rel₀, hi₀, hrun₀, hcn₀, hans₀, hsuf₀⟩ := ih ag_n hmem_v'
          rw [hz] at hsuf₀
          exact ⟨hv_eq, i₀, k₀, es₀, rel₀, by omega, hrun₀, hcn₀, hans₀,
            hsuf₀.trans (List.suffix_cons _ _)⟩
      · have hmem_n : Event.read q v ∈ (Run p t x n).1.2 := by rw [hz]; exact htail
        obtain ⟨hv, i₀, k₀, es₀, rel₀, hi₀, hrun₀, hcn₀, hans₀, hsuf₀⟩ := ih ag_n hmem_n
        rw [hz] at hsuf₀
        exact ⟨hv, i₀, k₀, es₀, rel₀, by omega, hrun₀, hcn₀, hans₀,
          hsuf₀.trans (List.suffix_cons _ _)⟩

/-- Suffix inclusion on reverse histories yields `Grow` on `replayCore` (`C_{i₀} ⊆ C*`). -/
theorem replayCore_grow_of_suffix {sz : Sizes} (d : Dig) (r : Starts) (T : DigTab)
    {es₀ es : History sz} (hsuf : es₀ <:+ es) :
    Grow (replayCore d r T es₀ emptyCore) (replayCore d r T es emptyCore) := by
  obtain ⟨pre, rfl⟩ := hsuf
  rw [replayCore_append]
  exact (replayCore_later d r T pre (replayCore_later d r T es₀ (tinv_empty d r T)).valid).grows

/-- Helper-closure membership `Event.Mem` at `replayCore` of a prefix `es₀ <:+ es` lifts to `es`. -/
theorem mem_terminal_of_suffix {sz : Sizes} (d : Dig) (r : Starts) (T : DigTab)
    (P : _root_.Alias29.U2754.DigestP.Point) (p₀ : _root_.Alias29.U2754.Digest.Place)
    (k : Fin 3) (A : ℕ → ℕ) {es₀ es : History sz} (hsuf : es₀ <:+ es)
    {j : ℕ} {site : _root_.Short2755.Primary.RootGame.Alias29.Site} {deg : ℕ}
    (hm : Event.Mem k
      (fun t : ↥(Wide.Scan2754P.gathered P (replayCore d r T es₀ emptyCore).sd p₀) => t.val)
      A j site deg) :
    Event.Mem k
      (fun t : ↥(Wide.Scan2754P.gathered P (replayCore d r T es emptyCore).sd p₀) => t.val)
      A j site deg :=
  Wide.Scan2754P.mem_prefix P _ _ p₀ k A (replayCore_grow_of_suffix d r T hsuf).sd hm

/-! ### 2. The four backwards local-step theorems on `ReaderGateOff` -/

section local_steps
variable {sz : Sizes} {K V : Type} (G : ReaderGateOff sz K V)
  (x : K × Coord → Label) {n : ℕ} (t : Raw sz Bool) (d : Tp n)
  (h : Hash) (η : Prop)

/-- At any gated query `gateAt G.fams q = some s`, `rule G.Δ` reduces to `(G.fams s.1).ans`. -/
theorem rule_at_gate {es : History sz} {q : Query} {s : GCell (ReaderGateOff.fams (K := K) G)}
    (hgate : gateAt (ReaderGateOff.fams (K := K) G) q = some s)
    (v : View (K × Coord)) :
    rule G.Δ es q v = ((ReaderGateOff.fams (K := K) G) s.1).ans es s.2 v := by
  have gd := gate_disj4 G.U G.R G.Q G.zavail G.M G.hid G.vs G.fi G.vo G.un G.pl G.Δ G.rs G.us
  obtain ⟨hdn, hnf⟩ := gd q s hgate
  unfold rule
  rw [hdn, if_neg hnf, G.ho]
  unfold gateOther
  rw [hgate]

/-- **Case 4 (Rows `2..45`, general deep cell):** at an uncached first read of a non-seed deep
cell `c` off `InputEvent` and `η`, `c.2 = gen G.Δ c.1` and `miss G.Δ es₀ c = none`. -/
theorem localStep_deep {i₀ : ℕ} {q : Query} {k₀ : BitVec 256 → Raw sz Bool}
    {es₀ : History sz} {rel₀ : K × Coord → Bool} {c : DCell}
    (hi₀ : i₀ < n)
    (hrun : Run ((schema G.Δ).service d) t x i₀ = ((Raw.ask q k₀, es₀), rel₀))
    (hcn : cached q es₀ = none)
    (hans : ((schema G.Δ).service d).answer es₀ q (PublicRun.visible x rel₀) = h q)
    (hdeep : deepAt G.Δ q = some c)
    (hnseed : kind G.Δ c.1 ≠ .seed)
    (nie : ¬ ∃ j < n, InputEvent G.Δ x t d (OtherEvent G.fams G.Δ x t d) j)
    (nη : ¬ η)
    (hfree_mark : c.2 ≠ gen G.Δ c.1 → tapeAt d es₀ = h q → η) :
    c.2 = gen G.Δ c.1 ∧ miss G.Δ es₀ c = none := by
  have hgen : c.2 = gen G.Δ c.1 := by
    by_contra hne
    have hnone : rule G.Δ es₀ q (PublicRun.visible x rel₀) = none := by
      unfold rule
      rw [hdeep]
      unfold deepRule
      rw [if_pos (.inr (.inr hne))]
    have htape : tapeAt d es₀ = h q := by
      change (rule G.Δ es₀ q (PublicRun.visible x rel₀)).getD (tapeAt d es₀) = h q at hans
      rw [hnone, Option.getD_none] at hans
      exact hans
    exact nη (hfree_mark hne htape)
  refine ⟨hgen, ?_⟩
  cases hmiss : miss G.Δ es₀ c with
  | none => rfl
  | some mo =>
    exfalso
    obtain ⟨μ, o⟩ := mo
    have ho : o = G.Δ.U μ := miss_gen G.Δ hgen hmiss
    subst ho
    exact nie ⟨i₀, hi₀, .inl ⟨q, k₀, es₀, rel₀, c, μ, hrun, hcn, hdeep, hmiss⟩⟩

/-- **Case 4a (Deep unary step):** recovers `c.2 = (G.Δ.U μ, 0)` and `G.Δ.avail es₀ μ = true`. -/
theorem localStep_deep_unary {i₀ : ℕ} {q : Query} {k₀ : BitVec 256 → Raw sz Bool}
    {es₀ : History sz} {rel₀ : K × Coord → Bool} {c : DCell} {μ : Loc}
    (hi₀ : i₀ < n)
    (hrun : Run ((schema G.Δ).service d) t x i₀ = ((Raw.ask q k₀, es₀), rel₀))
    (hcn : cached q es₀ = none)
    (hans : ((schema G.Δ).service d).answer es₀ q (PublicRun.visible x rel₀) = h q)
    (hdeep : deepAt G.Δ q = some c)
    (hkind : kind G.Δ c.1 = .unary μ)
    (nie : ¬ ∃ j < n, InputEvent G.Δ x t d (OtherEvent G.fams G.Δ x t d) j)
    (nη : ¬ η)
    (hfree_mark : c.2 ≠ gen G.Δ c.1 → tapeAt d es₀ = h q → η) :
    c.2 = (G.Δ.U μ, 0) ∧ G.Δ.avail es₀ μ = true := by
  have hnseed : kind G.Δ c.1 ≠ .seed := by rw [hkind]; simp
  obtain ⟨hgen, hmiss⟩ :=
    localStep_deep G x t d h η hi₀ hrun hcn hans hdeep hnseed nie nη hfree_mark
  have hgen' : c.2 = (G.Δ.U μ, 0) := by
    rw [hgen]; unfold gen; rw [hkind]
  refine ⟨hgen', ?_⟩
  unfold miss at hmiss
  rw [hkind] at hmiss
  by_cases hav : G.Δ.avail es₀ μ = true
  · exact hav
  · simp [hav] at hmiss

/-- **Case 4b (Deep pair step):** recovers `c.2 = (G.Δ.U a, G.Δ.U b)` and both children available. -/
theorem localStep_deep_pair {i₀ : ℕ} {q : Query} {k₀ : BitVec 256 → Raw sz Bool}
    {es₀ : History sz} {rel₀ : K × Coord → Bool} {c : DCell} {a b : Loc}
    (hi₀ : i₀ < n)
    (hrun : Run ((schema G.Δ).service d) t x i₀ = ((Raw.ask q k₀, es₀), rel₀))
    (hcn : cached q es₀ = none)
    (hans : ((schema G.Δ).service d).answer es₀ q (PublicRun.visible x rel₀) = h q)
    (hdeep : deepAt G.Δ q = some c)
    (hkind : kind G.Δ c.1 = .pair a b)
    (nie : ¬ ∃ j < n, InputEvent G.Δ x t d (OtherEvent G.fams G.Δ x t d) j)
    (nη : ¬ η)
    (hfree_mark : c.2 ≠ gen G.Δ c.1 → tapeAt d es₀ = h q → η) :
    c.2 = (G.Δ.U a, G.Δ.U b) ∧ G.Δ.avail es₀ a = true ∧ G.Δ.avail es₀ b = true := by
  have hnseed : kind G.Δ c.1 ≠ .seed := by rw [hkind]; simp
  obtain ⟨hgen, hmiss⟩ :=
    localStep_deep G x t d h η hi₀ hrun hcn hans hdeep hnseed nie nη hfree_mark
  have hgen' : c.2 = (G.Δ.U a, G.Δ.U b) := by
    rw [hgen]; unfold gen; rw [hkind]
  refine ⟨hgen', ?_, ?_⟩
  · unfold miss at hmiss
    rw [hkind] at hmiss
    by_cases ha : G.Δ.avail es₀ a = true
    · exact ha
    · simp [ha] at hmiss
  · unfold miss at hmiss
    rw [hkind] at hmiss
    by_cases ha : G.Δ.avail es₀ a = true
    · by_cases hb : G.Δ.avail es₀ b = true
      · exact hb
      · simp [ha, hb] at hmiss
    · simp [ha] at hmiss

/-- **Case 3 (Quarter pair at row `1` cap):** recovers `G.Q.Presc r` and availability of both
row-2 zero endpoints. -/
theorem localStep_quarter {i₀ : ℕ} {q : Query} {k₀ : BitVec 256 → Raw sz Bool}
    {es₀ : History sz} {rel₀ : K × Coord → Bool} {r : Ring}
    (hi₀ : i₀ < n)
    (hrun : Run ((schema G.Δ).service d) t x i₀ = ((Raw.ask q k₀, es₀), rel₀))
    (hcn : cached q es₀ = none)
    (hans : ((schema G.Δ).service d).answer es₀ q (PublicRun.visible x rel₀) = h q)
    (hgate : gateAt (ReaderGateOff.fams (K := K) G) q =
      some (⟨0, r⟩ : GCell (ReaderGateOff.fams (K := K) G)))
    (nie : ¬ ∃ j < n, InputEvent G.Δ x t d (OtherEvent G.fams G.Δ x t d) j)
    (nη : ¬ η)
    (hfree_mark : ¬ G.Q.Presc r → tapeAt d es₀ = h q → η) :
    G.Q.Presc r ∧
      G.zavail es₀ (G.Q.zeros r).1 = true ∧ G.zavail es₀ (G.Q.zeros r).2 = true := by
  have hrule := rule_at_gate G hgate (PublicRun.visible x rel₀) (es := es₀)
  have hpresc : G.Q.Presc r := by
    by_contra hnp
    have hnone : ((ReaderGateOff.fams (K := K) G) 0).ans es₀ r (PublicRun.visible x rel₀) = none :=
      ((ReaderGateOff.fams (K := K) G) 0).free_law es₀ r _ hnp
    have htape : tapeAt d es₀ = h q := by
      change (rule G.Δ es₀ q (PublicRun.visible x rel₀)).getD (tapeAt d es₀) = h q at hans
      rw [hrule, hnone, Option.getD_none] at hans
      exact hans
    exact nη (hfree_mark hnp htape)
  refine ⟨hpresc, ?_, ?_⟩
  · cases hz1 : G.zavail es₀ (G.Q.zeros r).1 with
    | true => rfl
    | false =>
      exfalso
      have hhit : G.Q.Hit G.zavail es₀ r := .inl ⟨hz1, hpresc.1⟩
      exact nie ⟨i₀, hi₀, .inr ⟨q, k₀, es₀, rel₀, ⟨0, r⟩, hrun, hcn, hgate, hhit⟩⟩
  · cases hz1 : G.zavail es₀ (G.Q.zeros r).1 with
    | false =>
      exfalso
      have hhit : G.Q.Hit G.zavail es₀ r := .inl ⟨hz1, hpresc.1⟩
      exact nie ⟨i₀, hi₀, .inr ⟨q, k₀, es₀, rel₀, ⟨0, r⟩, hrun, hcn, hgate, hhit⟩⟩
    | true =>
      cases hz2 : G.zavail es₀ (G.Q.zeros r).2 with
      | true => rfl
      | false =>
        exfalso
        have hhit : G.Q.Hit G.zavail es₀ r := .inr ⟨hz1, hz2, hpresc.2.1⟩
        exact nie ⟨i₀, hi₀, .inr ⟨q, k₀, es₀, rel₀, ⟨0, r⟩, hrun, hcn, hgate, hhit⟩⟩

/-- **Case 2 (Middle unary & half pair at rows `0, 1`):** recovers a matching candidate
`c ∈ G.M.cands r` with `G.M.Match r c` and no hidden variable source (`¬ Skipped G.hid es₀ c`). -/
theorem localStep_middle {i₀ : ℕ} {q : Query} {k₀ : BitVec 256 → Raw sz Bool}
    {es₀ : History sz} {rel₀ : K × Coord → Bool} {r : Ring}
    (hi₀ : i₀ < n)
    (hrun : Run ((schema G.Δ).service d) t x i₀ = ((Raw.ask q k₀, es₀), rel₀))
    (hcn : cached q es₀ = none)
    (hans : ((schema G.Δ).service d).answer es₀ q (PublicRun.visible x rel₀) = h q)
    (hgate : gateAt (ReaderGateOff.fams (K := K) G) q =
      some (⟨1, r⟩ : GCell (ReaderGateOff.fams (K := K) G)))
    (nie : ¬ ∃ j < n, InputEvent G.Δ x t d (OtherEvent G.fams G.Δ x t d) j)
    (nη : ¬ η)
    (hfree_mark : ¬ G.M.Presc r → tapeAt d es₀ = h q → η) :
    ∃ c ∈ G.M.cands r, G.M.Match r c ∧ ¬ Skipped G.hid es₀ c := by
  have hrule := rule_at_gate G hgate (PublicRun.visible x rel₀) (es := es₀)
  have hpresc : G.M.Presc r := by
    by_contra hnp
    have hnone : ((ReaderGateOff.fams (K := K) G) 1).ans es₀ r (PublicRun.visible x rel₀) = none :=
      ((ReaderGateOff.fams (K := K) G) 1).free_law es₀ r _ hnp
    have htape : tapeAt d es₀ = h q := by
      change (rule G.Δ es₀ q (PublicRun.visible x rel₀)).getD (tapeAt d es₀) = h q at hans
      rw [hrule, hnone, Option.getD_none] at hans
      exact hans
    exact nη (hfree_mark hnp htape)
  obtain ⟨c, hcm, hmatch⟩ := hpresc
  refine ⟨c, hcm, hmatch, ?_⟩
  intro hskip
  have hhit : G.M.Hit G.hid es₀ r := skip_hit G.vs G.fi G.vo hcm hmatch hskip
  exact nie ⟨i₀, hi₀, .inr ⟨q, k₀, es₀, rel₀, ⟨1, r⟩, hrun, hcn, hgate, hhit⟩⟩

/-- **Case 1a (Upper chain cell):** recovers `G.U.phys q` and `G.U.uavail es₀ q = true`. -/
theorem localStep_upper_chain {i₀ : ℕ} {q : Query} {k₀ : BitVec 256 → Raw sz Bool}
    {es₀ : History sz} {rel₀ : K × Coord → Bool} {hq_mem : q ∈ G.U.cells}
    (hi₀ : i₀ < n)
    (hrun : Run ((schema G.Δ).service d) t x i₀ = ((Raw.ask q k₀, es₀), rel₀))
    (hcn : cached q es₀ = none)
    (hans : ((schema G.Δ).service d).answer es₀ q (PublicRun.visible x rel₀) = h q)
    (hgate : gateAt (ReaderGateOff.fams (K := K) G) q =
      some (⟨3, ⟨q, hq_mem⟩⟩ : GCell (ReaderGateOff.fams (K := K) G)))
    (hchain : G.U.chain q)
    (nie : ¬ ∃ j < n, InputEvent G.Δ x t d (OtherEvent G.fams G.Δ x t d) j)
    (nη : ¬ η)
    (hfree_mark : ¬ G.U.Presc q → tapeAt d es₀ = h q → η) :
    G.U.phys q ∧ G.U.uavail es₀ q = true := by
  have hrule := rule_at_gate G hgate (PublicRun.visible x rel₀) (es := es₀)
  have hpresc : G.U.Presc q := by
    by_contra hnp
    have hnone : ((ReaderGateOff.fams (K := K) G) 3).ans es₀ ⟨q, hq_mem⟩
        (PublicRun.visible x rel₀) = none :=
      ((ReaderGateOff.fams (K := K) G) 3).free_law es₀ ⟨q, hq_mem⟩ _ hnp
    have htape : tapeAt d es₀ = h q := by
      change (rule G.Δ es₀ q (PublicRun.visible x rel₀)).getD (tapeAt d es₀) = h q at hans
      rw [hrule, hnone, Option.getD_none] at hans
      exact hans
    exact nη (hfree_mark hnp htape)
  have hphys : G.U.phys q := by
    unfold UData.Presc at hpresc
    rwa [if_pos hchain] at hpresc
  refine ⟨hphys, ?_⟩
  cases huav : G.U.uavail es₀ q with
  | true => rfl
  | false =>
    exfalso
    have hhit : G.U.Hit es₀ q := ⟨hchain, huav, G.pl q hchain hphys⟩
    exact nie ⟨i₀, hi₀, .inr ⟨q, k₀, es₀, rel₀, ⟨3, ⟨q, hq_mem⟩⟩, hrun, hcn, hgate, hhit⟩⟩

/-- **Case 1b (Upper fixed non-chain cell):** recovers `G.U.fixedP q`. -/
theorem localStep_upper_fixed {i₀ : ℕ} {q : Query} {k₀ : BitVec 256 → Raw sz Bool}
    {es₀ : History sz} {rel₀ : K × Coord → Bool} {hq_mem : q ∈ G.U.cells}
    (hrun : Run ((schema G.Δ).service d) t x i₀ = ((Raw.ask q k₀, es₀), rel₀))
    (hans : ((schema G.Δ).service d).answer es₀ q (PublicRun.visible x rel₀) = h q)
    (hgate : gateAt (ReaderGateOff.fams (K := K) G) q =
      some (⟨3, ⟨q, hq_mem⟩⟩ : GCell (ReaderGateOff.fams (K := K) G)))
    (hnchain : ¬ G.U.chain q)
    (nη : ¬ η)
    (hfree_mark : ¬ G.U.Presc q → tapeAt d es₀ = h q → η) :
    G.U.fixedP q := by
  have _ := hrun
  have hrule := rule_at_gate G hgate (PublicRun.visible x rel₀) (es := es₀)
  have hpresc : G.U.Presc q := by
    by_contra hnp
    have hnone : ((ReaderGateOff.fams (K := K) G) 3).ans es₀ ⟨q, hq_mem⟩
        (PublicRun.visible x rel₀) = none :=
      ((ReaderGateOff.fams (K := K) G) 3).free_law es₀ ⟨q, hq_mem⟩ _ hnp
    have htape : tapeAt d es₀ = h q := by
      change (rule G.Δ es₀ q (PublicRun.visible x rel₀)).getD (tapeAt d es₀) = h q at hans
      rw [hrule, hnone, Option.getD_none] at hans
      exact hans
    exact nη (hfree_mark hnp htape)
  unfold UData.Presc at hpresc
  rwa [if_neg hnchain] at hpresc

end local_steps

/-! ### 3. Assembly of `Scan2754P.StepsAt` and `StepsOff` from the four local steps -/

/-- The verifier's descent trace at `(P, xsA, yA)` on a 4-family `ReaderGateOff` run:
connects each row/degree query of the verifier trace to Cases 1–4 (`upper`/owner `start`,
`middle` rows `0, 1`, `quarter` row `1` cap, and `deep` rows `2..45`). -/
structure GateDescentTrace {sz : Sizes} {K V : Type} {n : ℕ}
    (G : ReaderGateOff sz K V) (d : Tp n) (h : Hash) (es_term : History sz) (η : Prop)
    (P : _root_.Alias29.U2754.DigestP.Point)
    (xsA : List _root_.Alias29.U2754.Digest.Answer)
    (yA : _root_.Alias29.U2754.Digest.Answer) where
  A : ℕ → ℕ
  At : ℕ → ℕ
  Id : ℕ → _root_.Short2755.Primary.RootGame.Alias29.Site → ℕ → Prop
  hAt : At 45 = 13 + (Event.last (Draw2754P.read P yA).2).c
  start :
    let p₀ := (Draw2754P.read P yA).1
    let τ := (Draw2754P.read P yA).2
    let k := Census.tier p₀
    Id 0 ((Event.path k τ).site 1) 0 ∧ Id 0 (Contacts.Sibling (Event.path k τ) 0) 0
  unaryQuery : ∀ (j : ℕ) (site : _root_.Short2755.Primary.RootGame.Alias29.Site) (e : ℕ),
    j ≤ 45 →
    (site = Contacts.Sibling (Event.path (Census.tier (Draw2754P.read P yA).1)
        (Draw2754P.read P yA).2) j ∧ e < Event.cutDeg (Draw2754P.read P yA).2 j ∨
     site = (Event.path (Census.tier (Draw2754P.read P yA).1)
        (Draw2754P.read P yA).2).site (j + 1) ∧ e < At j) →
    Id j site e →
    (∃ (q : Query) (v : BitVec 256) (c : DCell) (μ : Loc),
      Event.read q v ∈ es_term ∧
      deepAt G.Δ q = some c ∧
      kind G.Δ c.1 = .unary μ ∧
      (∀ es₀ : History sz, (c.2 ≠ gen G.Δ c.1 → tapeAt d es₀ = h q → η)) ∧
      (∀ es₀ : History sz, es₀ <:+ es_term →
        c.2 = (G.Δ.U μ, 0) → G.Δ.avail es₀ μ = true →
        Id j site (e + 1) ∧
          Event.Mem (Census.tier (Draw2754P.read P yA).1)
            (fun i : ↥(Wide.Scan2754P.gathered P xsA (Draw2754P.read P yA).1) => i.val)
            A j site (e + 1))) ∨
    (∃ (q : Query) (v : BitVec 256) (r : Ring),
      Event.read q v ∈ es_term ∧
      gateAt (ReaderGateOff.fams (K := K) G) q =
        some (⟨1, r⟩ : GCell (ReaderGateOff.fams (K := K) G)) ∧
      (∀ es₀ : History sz, (¬ G.M.Presc r → tapeAt d es₀ = h q → η)) ∧
      (∀ (es₀ : History sz) (c : List (Src V) × BitVec 256), es₀ <:+ es_term →
        c ∈ G.M.cands r → G.M.Match r c → ¬ Skipped G.hid es₀ c →
        Id j site (e + 1) ∧
          Event.Mem (Census.tier (Draw2754P.read P yA).1)
            (fun i : ↥(Wide.Scan2754P.gathered P xsA (Draw2754P.read P yA).1) => i.val)
            A j site (e + 1)))
  pairQuery : ∀ (j : ℕ), j < 45 →
    let site := (Event.path (Census.tier (Draw2754P.read P yA).1)
      (Draw2754P.read P yA).2).site (j + 1)
    Id j site (At j) →
    (∃ (q : Query) (v : BitVec 256) (r : Ring),
      Event.read q v ∈ es_term ∧
      gateAt (ReaderGateOff.fams (K := K) G) q =
        some (⟨1, r⟩ : GCell (ReaderGateOff.fams (K := K) G)) ∧
      (∀ es₀ : History sz, (¬ G.M.Presc r → tapeAt d es₀ = h q → η)) ∧
      (∀ (es₀ : History sz) (c : List (Src V) × BitVec 256), es₀ <:+ es_term →
        c ∈ G.M.cands r → G.M.Match r c → ¬ Skipped G.hid es₀ c →
        ∀ b : Bool,
          Id (j + 1) (_root_.Short2755.Primary.RootGame.Alias29.step site b) 0 ∧
            Event.Mem (Census.tier (Draw2754P.read P yA).1)
              (fun i : ↥(Wide.Scan2754P.gathered P xsA (Draw2754P.read P yA).1) => i.val)
              A (j + 1) (_root_.Short2755.Primary.RootGame.Alias29.step site b) 0)) ∨
    (∃ (q : Query) (v : BitVec 256) (r : Ring),
      Event.read q v ∈ es_term ∧
      gateAt (ReaderGateOff.fams (K := K) G) q =
        some (⟨0, r⟩ : GCell (ReaderGateOff.fams (K := K) G)) ∧
      (∀ es₀ : History sz, (¬ G.Q.Presc r → tapeAt d es₀ = h q → η)) ∧
      (∀ es₀ : History sz, es₀ <:+ es_term →
        G.Q.Presc r →
        G.zavail es₀ (G.Q.zeros r).1 = true →
        G.zavail es₀ (G.Q.zeros r).2 = true →
        ∀ b : Bool,
          Id (j + 1) (_root_.Short2755.Primary.RootGame.Alias29.step site b) 0 ∧
            Event.Mem (Census.tier (Draw2754P.read P yA).1)
              (fun i : ↥(Wide.Scan2754P.gathered P xsA (Draw2754P.read P yA).1) => i.val)
              A (j + 1) (_root_.Short2755.Primary.RootGame.Alias29.step site b) 0)) ∨
    (∃ (q : Query) (v : BitVec 256) (c : DCell) (l_loc r_loc : Loc),
      Event.read q v ∈ es_term ∧
      deepAt G.Δ q = some c ∧
      kind G.Δ c.1 = .pair l_loc r_loc ∧
      (∀ es₀ : History sz, (c.2 ≠ gen G.Δ c.1 → tapeAt d es₀ = h q → η)) ∧
      (∀ es₀ : History sz, es₀ <:+ es_term →
        c.2 = (G.Δ.U l_loc, G.Δ.U r_loc) →
        G.Δ.avail es₀ l_loc = true → G.Δ.avail es₀ r_loc = true →
        ∀ b : Bool,
          Id (j + 1) (_root_.Short2755.Primary.RootGame.Alias29.step site b) 0 ∧
            Event.Mem (Census.tier (Draw2754P.read P yA).1)
              (fun i : ↥(Wide.Scan2754P.gathered P xsA (Draw2754P.read P yA).1) => i.val)
              A (j + 1) (_root_.Short2755.Primary.RootGame.Alias29.step site b) 0))

/-- Assembles a `GateDescentTrace` on an agreed 4-family run off `InputEvent` and `η` into an
explicit `Scan2754P.StepsAt P xsA yA` witness. -/
def stepsAt_of_gate_trace {sz : Sizes} {K V : Type} {n : ℕ}
    (pg : Programs sz) (sk : SecretKey) (h : Hash)
    (G : ReaderGateOff sz K V) (x : K × Coord → Label) (t : Raw sz Bool) (d : Tp n)
    (η : Prop)
    (P : _root_.Alias29.U2754.DigestP.Point)
    (xsA : List _root_.Alias29.U2754.Digest.Answer)
    (yA : _root_.Alias29.U2754.Digest.Answer)
    (ag : ∀ i ≤ n, real pg sk h ((schema G.Δ).service d) t i = Run ((schema G.Δ).service d) t x i)
    (nie : ¬ ∃ j < n, InputEvent G.Δ x t d (OtherEvent G.fams G.Δ x t d) j)
    (nη : ¬ η)
    (tr : GateDescentTrace G d h (Run ((schema G.Δ).service d) t x n).1.2 η P xsA yA) :
    Wide.Scan2754P.StepsAt P xsA yA where
  A := tr.A
  At := tr.At
  Id := tr.Id
  hAt := tr.hAt
  start := tr.start
  mateStep := by
    intro j hj e he hid
    rcases tr.unaryQuery j _ e hj (.inl ⟨rfl, he⟩) hid with
      ⟨q, v, c, μ, hmem, hdeep, hkind, hmark, hstep⟩ |
      ⟨q, v, r, hmem, hgate, hmark, hstep⟩
    · obtain ⟨_, i₀, k₀, es₀, rel₀, hi₀, hrun₀, hcn₀, hans₀, hsuf₀⟩ :=
        first_read_of_history pg sk h ((schema G.Δ).service d) t x ag hmem
      obtain ⟨hgen, hav⟩ := localStep_deep_unary G x t d h η hi₀ hrun₀ hcn₀ hans₀
        hdeep hkind nie nη (hmark es₀)
      exact hstep es₀ hsuf₀ hgen hav
    · obtain ⟨_, i₀, k₀, es₀, rel₀, hi₀, hrun₀, hcn₀, hans₀, hsuf₀⟩ :=
        first_read_of_history pg sk h ((schema G.Δ).service d) t x ag hmem
      obtain ⟨c, hcm, hmatch, hnskip⟩ := localStep_middle G x t d h η hi₀ hrun₀ hcn₀ hans₀
        hgate nie nη (hmark es₀)
      exact hstep es₀ c hsuf₀ hcm hmatch hnskip
  actStep := by
    intro j hj e he hid
    rcases tr.unaryQuery j _ e hj (.inr ⟨rfl, he⟩) hid with
      ⟨q, v, c, μ, hmem, hdeep, hkind, hmark, hstep⟩ |
      ⟨q, v, r, hmem, hgate, hmark, hstep⟩
    · obtain ⟨_, i₀, k₀, es₀, rel₀, hi₀, hrun₀, hcn₀, hans₀, hsuf₀⟩ :=
        first_read_of_history pg sk h ((schema G.Δ).service d) t x ag hmem
      obtain ⟨hgen, hav⟩ := localStep_deep_unary G x t d h η hi₀ hrun₀ hcn₀ hans₀
        hdeep hkind nie nη (hmark es₀)
      exact hstep es₀ hsuf₀ hgen hav
    · obtain ⟨_, i₀, k₀, es₀, rel₀, hi₀, hrun₀, hcn₀, hans₀, hsuf₀⟩ :=
        first_read_of_history pg sk h ((schema G.Δ).service d) t x ag hmem
      obtain ⟨c, hcm, hmatch, hnskip⟩ := localStep_middle G x t d h η hi₀ hrun₀ hcn₀ hans₀
        hgate nie nη (hmark es₀)
      exact hstep es₀ c hsuf₀ hcm hmatch hnskip
  pairStep := by
    intro j hj hid b
    rcases tr.pairQuery j hj hid with
      ⟨q, v, r, hmem, hgate, hmark, hstep⟩ |
      ⟨q, v, r, hmem, hgate, hmark, hstep⟩ |
      ⟨q, v, c, l_loc, r_loc, hmem, hdeep, hkind, hmark, hstep⟩
    · obtain ⟨_, i₀, k₀, es₀, rel₀, hi₀, hrun₀, hcn₀, hans₀, hsuf₀⟩ :=
        first_read_of_history pg sk h ((schema G.Δ).service d) t x ag hmem
      obtain ⟨c, hcm, hmatch, hnskip⟩ := localStep_middle G x t d h η hi₀ hrun₀ hcn₀ hans₀
        hgate nie nη (hmark es₀)
      exact hstep es₀ c hsuf₀ hcm hmatch hnskip b
    · obtain ⟨_, i₀, k₀, es₀, rel₀, hi₀, hrun₀, hcn₀, hans₀, hsuf₀⟩ :=
        first_read_of_history pg sk h ((schema G.Δ).service d) t x ag hmem
      obtain ⟨hpresc, hz1, hz2⟩ := localStep_quarter G x t d h η hi₀ hrun₀ hcn₀ hans₀
        hgate nie nη (hmark es₀)
      exact hstep es₀ hsuf₀ hpresc hz1 hz2 b
    · obtain ⟨_, i₀, k₀, es₀, rel₀, hi₀, hrun₀, hcn₀, hans₀, hsuf₀⟩ :=
        first_read_of_history pg sk h ((schema G.Δ).service d) t x ag hmem
      obtain ⟨hgen, hl, hr⟩ := localStep_deep_pair G x t d h η hi₀ hrun₀ hcn₀ hans₀
        hdeep hkind nie nη (hmark es₀)
      exact hstep es₀ hsuf₀ hgen hl hr b

/-- Discharges `StepsOff` for a single 4-family `ReaderGateOff` instance. -/
theorem stepsOff_gate {sz : Sizes} {K V : Type} {n : ℕ}
    (pg : Programs sz) (sk : SecretKey) (h : Hash)
    (G : ReaderGateOff sz K V) (x : K × Coord → Label) (t : Raw sz Bool) (d : Tp n)
    (Keep I L η : Prop)
    (P : _root_.Alias29.U2754.DigestP.Point)
    (xsA : List _root_.Alias29.U2754.Digest.Answer)
    (yA : _root_.Alias29.U2754.Digest.Answer)
    (htrace : Keep →
      ¬ IGen sk ((schema G.Δ).service d) t x n →
      (¬ ∃ j < n, InputEvent G.Δ x t d (OtherEvent G.fams G.Δ x t d) j) →
      (∀ i ≤ n, real pg sk h ((schema G.Δ).service d) t i = Run ((schema G.Δ).service d) t x i) →
      ¬ (I ∨ L) → ¬ η →
      Nonempty (GateDescentTrace G d h (Run ((schema G.Δ).service d) t x n).1.2 η P xsA yA)) :
    StepsOff pg sk h ((schema G.Δ).service d) t x (fun _ => 1) Keep
      (InputEvent G.Δ x t d (OtherEvent G.fams G.Δ x t d))
      (IGen sk ((schema G.Δ).service d) t x n) False (I ∨ L) False η P xsA yA n := by
  intro kp _ ig nie ag _ nuf _ nη
  obtain ⟨tr⟩ := htrace kp ig nie ag nuf nη
  exact ⟨stepsAt_of_gate_trace pg sk h G x t d η P xsA yA ag nie nη tr⟩

/-- Discharges `so : StepsOff` in the exact grid binder shape of
`ReaderGrid2752.installedPath2752_gates` and `ReaderResidual2752.installedPath2752_gates_pop`. -/
theorem stepsOff_grid {sz : Sizes} {K V Ω₀ : Type} (Us : Ω₀ → Prop) (N : ℕ)
    (pg : Programs sz)
    (Δω : {ω // Us ω} → Deep sz K)
    (dω : {ω // Us ω} → Tp N)
    (tω : {ω // Us ω} → Raw sz Bool)
    (xω : {ω // Us ω} → K × Coord → Label)
    (G : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ReaderGateOff sz K V)
    (hΔ : ∀ ω a s, (G ω a s).Δ = Δω ω)
    (Keep I L η : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (P : _root_.Alias29.U2754.DigestP.Point)
    (xsA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → List _root_.Alias29.U2754.Digest.Answer)
    (yA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → _root_.Alias29.U2754.Digest.Answer)
    (htrace : ∀ (ω : {ω // Us ω}) (a s : Fin (2^128)),
      Keep ω.1 a s →
      ¬ IGen (key a s) (gridService Δω dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIE Δω dω tω xω G ω a s j) →
      (∀ i ≤ N, real pg (key a s) (gridDest Δω dω tω xω G ω a s)
        (gridService Δω dω ω) (tω ω) i = Run (gridService Δω dω ω) (tω ω) (xω ω) i) →
      ¬ (I ω.1 a s ∨ L ω.1 a s) → ¬ η ω.1 a s →
      Nonempty (GateDescentTrace (G ω a s) (dω ω) (gridDest Δω dω tω xω G ω a s)
        (Run (gridService Δω dω ω) (tω ω) (xω ω) N).1.2 (η ω.1 a s)
        P (xsA ω a s) (yA ω a s))) :
    ∀ (ω : {ω // Us ω}) (a s : Fin (2^128)),
      StepsOff pg (key a s) (gridDest Δω dω tω xω G ω a s)
        (gridService Δω dω ω) (tω ω) (xω ω) (fun _ => 1) (Keep ω.1 a s)
        (gridIE Δω dω tω xω G ω a s)
        (IGen (key a s) (gridService Δω dω ω) (tω ω) (xω ω) N)
        False (I ω.1 a s ∨ L ω.1 a s) False (η ω.1 a s)
        P (xsA ω a s) (yA ω a s) N := by
  intro ω a s kp _ ig nie ag _ nuf _ nη
  obtain ⟨tr⟩ := htrace ω a s kp ig nie ag nuf nη
  have hsvc : (schema (G ω a s).Δ).service (dω ω) = gridService Δω dω ω := by
    unfold gridService; rw [hΔ ω a s]
  have hie : InputEvent (G ω a s).Δ (xω ω) (tω ω) (dω ω)
      (OtherEvent (G ω a s).fams (G ω a s).Δ (xω ω) (tω ω) (dω ω)) =
      gridIE Δω dω tω xω G ω a s := by
    unfold gridIE; rw [hΔ ω a s]
  have ag' : ∀ i ≤ N,
      real pg (key a s) (gridDest Δω dω tω xω G ω a s)
        ((schema (G ω a s).Δ).service (dω ω)) (tω ω) i =
      Run ((schema (G ω a s).Δ).service (dω ω)) (tω ω) (xω ω) i := by
    rw [hsvc]; exact ag
  have nie' : ¬ ∃ j < N,
      InputEvent (G ω a s).Δ (xω ω) (tω ω) (dω ω)
        (OtherEvent (G ω a s).fams (G ω a s).Δ (xω ω) (tω ω) (dω ω)) j := by
    rw [hie]; exact nie
  have tr' : GateDescentTrace (G ω a s) (dω ω) (gridDest Δω dω tω xω G ω a s)
      (Run ((schema (G ω a s).Δ).service (dω ω)) (tω ω) (xω ω) N).1.2 (η ω.1 a s)
      P (xsA ω a s) (yA ω a s) := by
    rw [hsvc]; exact tr
  exact ⟨stepsAt_of_gate_trace pg (key a s) (gridDest Δω dω tω xω G ω a s)
    (G ω a s) (xω ω) (tω ω) (dω ω) (η ω.1 a s) P (xsA ω a s) (yA ω a s) ag' nie' nη tr'⟩

#print axioms cached_some_mem
#print axioms first_read_of_history
#print axioms replayCore_grow_of_suffix
#print axioms mem_terminal_of_suffix
#print axioms rule_at_gate
#print axioms localStep_deep
#print axioms localStep_deep_unary
#print axioms localStep_deep_pair
#print axioms localStep_quarter
#print axioms localStep_middle
#print axioms localStep_upper_chain
#print axioms localStep_upper_fixed
#print axioms stepsAt_of_gate_trace
#print axioms stepsOff_gate
#print axioms stepsOff_grid
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
