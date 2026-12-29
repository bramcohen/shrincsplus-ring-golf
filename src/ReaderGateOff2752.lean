import ReaderPath2752

/-! The four-family gate in the conclusion-transfer form (R7, referee B2).

The helpers `prescribed_canon`, `tableword4` and `bg_reduce` are applied at a model table `T₀`.
Their conclusions are then moved to the actual pre-exchange table `T`, which agrees with `T₀`
only off the free set `N = N0 Δ (N1 fams)`.  Each conclusion is read only at cells outside `N`,
and the disjointness `GateDisj` places them there:
* `prescribed_off`: decoded nonseed deep cells at the genuine operand are not `FreeDeep`, and they
  are not in `N1` because gated cells are not deep.
* `tableword_off`: prescribed gated cells are not `FreeGate` and not deep.
* `bgform_off`, `background_off`: non-deep forms and non-gated queries are outside both parts.
* `tableword4_cells`: `TableWord` for `fams4` from premises at **decoded prescribed** cells only
  (quarter, middle candidates, recorded, upper).  It can replace `tableword4` at either table.
* `ReaderGateOff`, `coupledFour2752_off`: the gate with `T₀`, `hN : ∀ q ∉ N, T q = T₀ q` and the
  helper premises at `T₀`.  Coupled holds at the actual `T`.

Left to the instance (R7): choosing `T₀` and proving the helper premises there, the agreement
`hN`, the reclassification of deleted middle cells (`MData.decode` excludes `.none`, so they
leave the middle gate and are background or free), and that no physical hit is lost by it.
-/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Alias29.U2752.Coupled (Adaptive destFull dest_fresh dest_same Cells exchange sum_transfer)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (ActionRate actionTable2752 actionTable2752_valid)
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq msg words)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal
open Channel.Live

open _root_.Alias29.Contest
open Alias29.U2752.PlayerPath (hits hitPairs pair_count)




variable {sz : Sizes} {K : Type}

section transfer
variable {m : ℕ} (fams : Fin m → Family sz K) (Δ : Deep sz K) (T T₀ : Query → BitVec 256)
  (gd : GateDisj fams Δ) (hN : ∀ q, q ∉ N0 Δ (N1 fams) → T q = T₀ q)

omit gd hN in
theorem not_mem_N0 {q : Query} (h1 : ¬ FreeDeep Δ q) (h2 : ¬ FreeGate fams q) :
    q ∉ N0 Δ (N1 fams) := by
  unfold N0
  rw [Finset.mem_union, mem_Ndeep, mem_N1]
  tauto

include gd hN in
theorem prescribed_off (pr : Prescribed Δ T₀) : Prescribed Δ T := by
  intro q c e ns g
  rw [hN q ?_]
  · exact pr q c e ns g
  apply not_mem_N0
  · rintro ⟨c', e', h'⟩
    rw [e] at e'
    cases e'
    rcases h' with h' | h'
    · exact ns h'
    · exact h' g
  · rintro ⟨s, es, _⟩
    rw [(gd q s es).1] at e
    cases e

include gd hN in
theorem tableword_off (tw : TableWord fams T₀) : TableWord fams T := by
  intro q s e ps
  rw [hN q ?_]
  · exact tw q s e ps
  apply not_mem_N0
  · rintro ⟨c, e', _⟩
    rw [(gd q s e).1] at e'
    cases e'
  · rintro ⟨s', e', np⟩
    rw [e] at e'
    cases e'
    exact np ps

include gd hN in
theorem bgform_off (sk : SecretKey) (bf : BgForm Δ sk T₀) : BgForm Δ sk T := by
  intro q dn f ng
  rw [hN q ?_]
  · exact bf q dn f ng
  apply not_mem_N0
  · rintro ⟨c, e, _⟩
    rw [dn] at e
    cases e
  · rintro ⟨s, e, _⟩
    exact (gd q s e).2 f

omit gd in
include hN in
theorem background_off (bg : Query → BitVec 256) (sk : SecretKey)
    (bk : Background fams bg Δ sk T₀) : Background fams bg Δ sk T := by
  intro q dn nf gn ng
  rw [hN q ?_]
  · exact bk q dn nf gn ng
  apply not_mem_N0
  · rintro ⟨c, e, _⟩
    rw [dn] at e
    cases e
  · rintro ⟨s, e, _⟩
    rw [gn] at e
    cases e

end transfer

section cells
variable (U : UData sz) {V : Type} (R : RData) (Q : QData) (zavail : History sz → Loc → Bool)
  (M : MData V) (hid : History sz → V → Prop) (vs : VarSel M) (fi : FixedIn M) (vo : ValOut M)
  (un : UniqueM M) (pl : PhysLive U)

/-- `TableWord` for `fams4` from premises at decoded prescribed cells only. -/
theorem tableword4_cells (T : Query → BitVec 256)
    (hQ : ∀ q r, Q.decode q = some r → Q.Presc r → Q.W r = T (ringQuery r))
    (cw : ∀ q r, M.decode q = some r → ∀ c, c ∈ M.cands r → M.Match r c → c.2 = T (ringQuery r))
    (hR : ∀ q ∈ R.cells, R.Presc q → R.W q = T q)
    (hU : ∀ q ∈ U.cells, U.Presc q → U.W q = T q) :
    TableWord (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) T := by
  intro q s e ps
  obtain ⟨kk, c⟩ := s
  have dc := gateAt_some _ e
  simp only at dc ps ⊢
  match kk, c, dc, ps with
  | ⟨0, _⟩, c, dc, ps =>
    have p : Q.Presc c := ps
    have d : Q.decode q = some c := dc
    exact (congrArg T (Q.dec_enc q c d)).trans (hQ q c d p).symm
  | ⟨1, _⟩, c, dc, ps =>
    have p : M.Presc c := ps
    have d : M.decode q = some c := dc
    have w : T (ringQuery c) = M.word c := by
      unfold MData.word
      rw [dif_pos p]
      exact (cw q c d _ p.choose_spec.1 p.choose_spec.2).symm
    exact (congrArg T (M.dec_enc q c d)).trans w
  | ⟨2, _⟩, c, dc, ps =>
    have p : R.Presc c.1 := ps
    show T q = R.W c.1
    change (@dite _ (q ∈ R.cells) (Classical.propDecidable _) (fun h => some ⟨q, h⟩)
      (fun _ => none)) = some c at dc
    split at dc
    · rename_i hq
      cases dc
      exact (hR q hq p).symm
    · cases dc
  | ⟨3, _⟩, c, dc, ps =>
    have p : U.Presc c.1 := ps
    show T q = U.W c.1
    change (@dite _ (q ∈ U.cells) (Classical.propDecidable _) (fun h => some ⟨q, h⟩)
      (fun _ => none)) = some c at dc
    split at dc
    · rename_i hq
      cases dc
      exact (hU q hq p).symm
    · cases dc

end cells

/-- The physical four-family gate with a model table `T₀`. -/
structure ReaderGateOff (sz : Sizes) (K V : Type) where
  Δ : Deep sz K
  allSites : AllSites Δ
  Q : QData
  zavail : History sz → Loc → Bool
  M : MData V
  hid : History sz → V → Prop
  vs : VarSel M
  fi : FixedIn M
  vo : ValOut M
  un : UniqueM M
  R : RData
  U : UData sz
  pl : PhysLive U
  bg : Query → BitVec 256
  T : Query → BitVec 256
  T₀ : Query → BitVec 256
  sk : SecretKey
  ho : Δ.other = gateOther (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) bg
  hb : Δ.bg = bg
  rs : RecShape R
  us : UpShape U
  hN : ∀ q, q ∉ N0 Δ (N1 (fams4 (K := K) U R Q zavail M hid vs fi vo un pl)) → T q = T₀ q
  hD : ∀ l, kind Δ l ≠ .out → kind Δ l ≠ .seed → Δ.D l (Δ.U l) = T₀ (deepQuery (l, gen Δ l))
  hQ : ∀ q r, Q.decode q = some r → Q.Presc r → Q.W r = T₀ (ringQuery r)
  cw : ∀ q r, M.decode q = some r → ∀ c, c ∈ M.cands r → M.Match r c → c.2 = T₀ (ringQuery r)
  hR : ∀ q ∈ R.cells, R.Presc q → R.W q = T₀ q
  hU : ∀ q ∈ U.cells, U.Presc q → U.W q = T₀ q
  Inst : Query → Prop
  hT : ∀ q, deepAt Δ q = none →
    gateAt (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) q = none → ¬ Inst q → T₀ q = bg q
  hI : ∀ q, Inst q → Gen sk q

variable {V : Type} (G : ReaderGateOff sz K V)

abbrev ReaderGateOff.fams : Fin 4 → Family sz K :=
  fams4 (K := K) G.U G.R G.Q G.zavail G.M G.hid G.vs G.fi G.vo G.un G.pl

/-- **R7**, conclusion-transfer form: `Coupled` at the actual table `T`. -/
theorem coupledFour2752_off (x : K × Coord → Label) {n : ℕ} (t : Raw sz Bool) (d : Tp n)
    (pg : Programs sz) :
    Coupled pg G.sk (destS (schema G.Δ) (N0 G.Δ (N1 G.fams)) t x G.sk G.T d)
      ((schema G.Δ).service d) t x (InputEvent G.Δ x t d (OtherEvent G.fams G.Δ x t d)) n := by
  have gd := gate_disj4 G.U G.R G.Q G.zavail G.M G.hid G.vs G.fi G.vo G.un G.pl G.Δ G.rs G.us
  have bf0 : BgForm G.Δ G.sk G.T₀ := by
    intro q dn f ng
    have gn : gateAt G.fams q = none := by
      cases e : gateAt G.fams q with
      | none => rfl
      | some s => exact absurd f (gd q s e).2
    rw [G.hb]
    exact G.hT q dn gn (fun i => ng (G.hI q i))
  have bk0 : Background G.fams G.bg G.Δ G.sk G.T₀ :=
    fun q dn _ gn ng => G.hT q dn gn (fun i => ng (G.hI q i))
  have tw0 := tableword4_cells (K := K) G.U G.R G.Q G.zavail G.M G.hid G.vs G.fi G.vo G.un G.pl G.T₀
    G.hQ G.cw G.hR G.hU
  exact coupled_full4 G.U G.R G.Q G.zavail G.M G.hid G.vs G.fi G.vo G.un G.pl G.bg G.Δ x t G.sk d
    G.T pg G.ho gd
    (prescribed_off G.fams G.Δ G.T G.T₀ gd G.hN (prescribed_canon G.Δ G.T₀ G.hD))
    (bgform_off G.fams G.Δ G.T G.T₀ gd G.hN G.sk bf0)
    (tableword_off G.fams G.Δ G.T G.T₀ gd G.hN tw0)
    (background_off G.fams G.Δ G.T G.T₀ G.hN G.bg G.sk bk0)

#print axioms prescribed_off
#print axioms tableword_off
#print axioms bgform_off
#print axioms background_off
#print axioms tableword4_cells
#print axioms coupledFour2752_off
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
