import ReaderUpperCells2752

/-! Family disjointness, padding and the generic `Δω` grid gate for R7 (VacuityAudit8_2752.md,
item (iv)).

* `FamDisj fams`: at most one family decodes any query.  Then the gate picks that family
  (`gateAt_of_decode`), and `TableWord` gives the per-family cell premises of `tableword4_cells`
  (`hQ_of_tw`, `cw_of_tw` with `UniqueM`, `hR_of_tw`, `hU_of_tw`).  So under disjointness
  `TableWord fams4 T` is equivalent to those premises.
* `fams4_disj`: `FamDisj` for the four §4 families from four checkable facts:
  - no query is decoded by both quarter and middle;
  - recorded cells are decoded by neither;
  - upper cells do not have low byte 231;
  - recorded and upper cells are disjoint.
* `gate_none_low`, `low_bg`: a query with low byte 255 (padding) or 3 (a framed message) that is
  not a recorded or upper cell is ungated, not deep, not a form and not genuine.  So `Place` makes
  its table word the background word.  `padQ = ⟨0, 255⟩` is the instance (`padQ_bg`).
* `GridData`, `GridData.gate`: the R7 gate at every grid point `(ω, a, s)` from ω-indexed data
  and a table `Tf ω a s`.  The gate is `ReaderGateP.ofPlaced` at `Δω ω` and key `key a s`, so the
  grid premises `hΔ` and `hk` of `installedPath2752_place` hold by `rfl` (`gate_Δ`, `gate_sk`).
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

section disj
variable {m : ℕ} (fams : Fin m → Family sz K)

/-- At most one family decodes any query. -/
def FamDisj : Prop :=
  ∀ q (k k' : Fin m) (c : (fams k).C) (c' : (fams k').C), (fams k).decode q = some c →
    (fams k').decode q = some c' → k = k'

theorem gateAt_of_decode (hd : FamDisj fams) {q : Query} {k : Fin m} {c : (fams k).C}
    (h : (fams k).decode q = some c) : gateAt fams q = some ⟨k, c⟩ := by
  cases e : gateAt fams q with
  | none =>
    exfalso
    unfold gateAt at e
    split at e
    · cases e
    · next hn => exact hn ⟨k, c, h⟩
  | some s =>
    obtain ⟨k', c'⟩ := s
    have d := gateAt_some fams e
    have hk : k' = k := hd q k' k c' c d h
    subst hk
    rw [h] at d
    injection d with d
    subst d
    rfl

theorem tableword_cell (hd : FamDisj fams) {T : Query → BitVec 256} (tw : TableWord fams T)
    {q : Query} {k : Fin m} {c : (fams k).C} (h : (fams k).decode q = some c)
    (ps : (fams k).Presc c) : T q = (fams k).word c :=
  tw q ⟨k, c⟩ (gateAt_of_decode fams hd h) ps
end disj

section four
variable (U : UData sz) {V : Type} (R : RData) (Q : QData) (zavail : History sz → Loc → Bool)
  (M : MData V) (hid : History sz → V → Prop) (vs : VarSel M) (fi : FixedIn M) (vo : ValOut M)
  (un : UniqueM M) (pl : PhysLive U)

/-- Which family decodes a query. -/
theorem idx_of {q : Query} {k : Fin 4}
    {c : (fams4 (K := K) U R Q zavail M hid vs fi vo un pl k).C}
    (d : (fams4 (K := K) U R Q zavail M hid vs fi vo un pl k).decode q = some c) :
    (k.val = 0 ∧ Q.decode q ≠ none) ∨ (k.val = 1 ∧ M.decode q ≠ none) ∨
      (k.val = 2 ∧ q ∈ R.cells) ∨ (k.val = 3 ∧ q ∈ U.cells) := by
  match k, c, d with
  | ⟨0, _⟩, c, d =>
    have d' : Q.decode q = some c := d
    exact .inl ⟨rfl, by rw [d']; exact Option.some_ne_none _⟩
  | ⟨1, _⟩, c, d =>
    have d' : M.decode q = some c := d
    exact .inr (.inl ⟨rfl, by rw [d']; exact Option.some_ne_none _⟩)
  | ⟨2, _⟩, c, d =>
    change (@dite _ (q ∈ R.cells) (Classical.propDecidable _) (fun h => some ⟨q, h⟩)
      (fun _ => none)) = some c at d
    split at d
    · next hq => exact .inr (.inr (.inl ⟨rfl, hq⟩))
    · cases d
  | ⟨3, _⟩, c, d =>
    change (@dite _ (q ∈ U.cells) (Classical.propDecidable _) (fun h => some ⟨q, h⟩)
      (fun _ => none)) = some c at d
    split at d
    · next hq => exact .inr (.inr (.inr ⟨rfl, hq⟩))
    · cases d

/-- Disjointness of the four §4 families from four checkable facts. -/
theorem fams4_disj (hQM : ∀ q, Q.decode q = none ∨ M.decode q = none)
    (hRq : ∀ q ∈ R.cells, Q.decode q = none ∧ M.decode q = none)
    (hU : ∀ q ∈ U.cells, q.2.toNat % 256 ≠ 231) (hRU : ∀ q ∈ R.cells, q ∉ U.cells) :
    FamDisj (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) := by
  intro q k k' c c' d d'
  have nAB : ¬ (Q.decode q ≠ none ∧ M.decode q ≠ none) := fun ⟨a, b⟩ => (hQM q).elim a b
  have nAC : ¬ (Q.decode q ≠ none ∧ q ∈ R.cells) := fun ⟨a, c⟩ => a (hRq q c).1
  have nBC : ¬ (M.decode q ≠ none ∧ q ∈ R.cells) := fun ⟨b, c⟩ => b (hRq q c).2
  have nAD : ¬ (Q.decode q ≠ none ∧ q ∈ U.cells) := fun ⟨a, u⟩ => a (qdecode_none Q (hU q u))
  have nBD : ¬ (M.decode q ≠ none ∧ q ∈ U.cells) := fun ⟨b, u⟩ => b (mdecode_none M (hU q u))
  have nCD : ¬ (q ∈ R.cells ∧ q ∈ U.cells) := fun ⟨c, u⟩ => hRU q c u
  apply Fin.ext
  rcases idx_of U R Q zavail M hid vs fi vo un pl d with ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩ <;>
  rcases idx_of U R Q zavail M hid vs fi vo un pl d' with ⟨h', b⟩ | ⟨h', b⟩ | ⟨h', b⟩ | ⟨h', b⟩ <;>
  first | omega | (exfalso; tauto)

variable (hd : FamDisj (fams4 (K := K) U R Q zavail M hid vs fi vo un pl)) (T : Query → BitVec 256)
  (tw : TableWord (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) T)

include hd tw in
theorem hQ_of_tw : ∀ q r, Q.decode q = some r → Q.Presc r → Q.W r = T (ringQuery r) := by
  intro q r e ps
  have h := tableword_cell (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) hd tw (k := 0)
    (c := r) e ps
  exact h.symm.trans (congrArg T (Q.dec_enc q r e))

include hd tw in
theorem cw_of_tw : ∀ q r, M.decode q = some r → ∀ c, c ∈ M.cands r → M.Match r c →
    c.2 = T (ringQuery r) := by
  intro q r e c hc hm
  have ps : M.Presc r := ⟨c, hc, hm⟩
  have h : T q = M.word r :=
    tableword_cell (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) hd tw (k := 1) (c := r) e ps
  have hw : M.word r = c.2 := by
    unfold MData.word
    rw [dif_pos ps]
    exact congrArg Prod.snd (un r _ c ps.choose_spec.1 hc ps.choose_spec.2 hm)
  exact (hw.symm.trans h.symm).trans (congrArg T (M.dec_enc q r e))

include hd tw in
theorem hR_of_tw : ∀ q ∈ R.cells, R.Presc q → R.W q = T q := by
  intro q hq ps
  have d : (fams4 (K := K) U R Q zavail M hid vs fi vo un pl 2).decode q =
      some (⟨q, hq⟩ : {q // q ∈ R.cells}) := by
    change (@dite _ (q ∈ R.cells) (Classical.propDecidable _) (fun h => some ⟨q, h⟩)
      (fun _ => none)) = some (⟨q, hq⟩ : {q // q ∈ R.cells})
    rw [dif_pos hq]
  exact (tableword_cell (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) hd tw d ps).symm

include hd tw in
theorem hU_of_tw : ∀ q ∈ U.cells, U.Presc q → U.W q = T q := by
  intro q hq ps
  have d : (fams4 (K := K) U R Q zavail M hid vs fi vo un pl 3).decode q =
      some (⟨q, hq⟩ : {q // q ∈ U.cells}) := by
    change (@dite _ (q ∈ U.cells) (Classical.propDecidable _) (fun h => some ⟨q, h⟩)
      (fun _ => none)) = some (⟨q, hq⟩ : {q // q ∈ U.cells})
    rw [dif_pos hq]
  exact (tableword_cell (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) hd tw d ps).symm

omit hd tw in
/-- A query with low byte other than 231, outside the recorded and upper cells, is ungated. -/
theorem gate_none_low {q : Query} (h : q.2.toNat % 256 ≠ 231) (hr : q ∉ R.cells)
    (hu : q ∉ U.cells) : gateAt (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) q = none := by
  cases e : gateAt (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) q with
  | none => rfl
  | some s =>
    exfalso
    have d := gateAt_some _ e
    rcases idx_of U R Q zavail M hid vs fi vo un pl d with ⟨_, a⟩ | ⟨_, a⟩ | ⟨_, a⟩ | ⟨_, a⟩
    · exact a (qdecode_none Q h)
    · exact a (mdecode_none M h)
    · exact hr a
    · exact hu a

omit hd tw in
theorem not_gen_of_form {sk : SecretKey} {q : Query} (nf : ¬ Form q) : ¬ Gen sk q := by
  intro g
  rcases g with g | g
  · exact nf (Or.inl g.1)
  · exact nf (Or.inr g.2.1)

omit hd tw in
/-- At a padding or framed query outside the recorded and upper cells, `Place` gives the
background word. -/
theorem low_bg (Δ : Deep sz K) (bg : Query → BitVec 256) (sk : SecretKey)
    (pc : Place (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) Δ bg sk T) {q : Query}
    (h : q.2.toNat % 256 = 255 ∨ q.2.toNat % 256 = 3) (hr : q ∉ R.cells) (hu : q ∉ U.cells) :
    T q = bg q := by
  have h' : q.2.toNat % 256 ≠ 1 ∧ q.2.toNat % 256 ≠ 2 ∧ q.2.toNat % 256 ≠ 231 := by
    rcases h with h | h <;> omega
  have sh : Shape q := Or.inr (Or.inl h')
  obtain ⟨dn, nf⟩ := shape_disj Δ sh
  exact pc.2.2 q dn (gate_none_low U R Q zavail M hid vs fi vo un pl h'.2.2 hr hu)
    (not_gen_of_form nf)

/-- The padding query. -/
def padQ : Query := ⟨0, BitVec.ofNat 512 255⟩

theorem padQ_low : padQ.2.toNat % 256 = 255 := by
  show (BitVec.ofNat 512 255).toNat % 256 = 255
  rw [BitVec.toNat_ofNat] <;> norm_num

omit hd tw in
theorem padQ_bg (Δ : Deep sz K) (bg : Query → BitVec 256) (sk : SecretKey)
    (pc : Place (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) Δ bg sk T)
    (hr : padQ ∉ R.cells) (hu : padQ ∉ U.cells) : T padQ = bg padQ :=
  low_bg U R Q zavail M hid vs fi vo un pl T Δ bg sk pc (.inl padQ_low) hr hu
end four

section grid
variable {V : Type} {Ω : Type}

/-- ω-indexed R7 data: everything in the gate except the key and the table. -/
structure GridData (sz : Sizes) (K V Ω : Type) where
  Δ : Ω → Deep sz K
  allSites : ∀ ω, AllSites (Δ ω)
  Q : Ω → QData
  zavail : Ω → History sz → Loc → Bool
  M : Ω → MData V
  hid : Ω → History sz → V → Prop
  vs : ∀ ω, VarSel (M ω)
  fi : ∀ ω, FixedIn (M ω)
  vo : ∀ ω, ValOut (M ω)
  un : ∀ ω, UniqueM (M ω)
  R : Ω → RData
  U : Ω → UData sz
  pl : ∀ ω, PhysLive (U ω)
  bg : Ω → Query → BitVec 256
  ho : ∀ ω, (Δ ω).other = gateOther (fams4 (K := K) (U ω) (R ω) (Q ω) (zavail ω) (M ω) (hid ω)
    (vs ω) (fi ω) (vo ω) (un ω) (pl ω)) (bg ω)
  hb : ∀ ω, (Δ ω).bg = bg ω
  rs : ∀ ω, RecShape (R ω)
  us : ∀ ω, UpShape (U ω)

/-- The R7 gate at a grid point, at the canonical table built from `Tf ω a s`. -/
def GridData.gate (D : GridData sz K V Ω) (Tf : Ω → Fin (2^128) → Fin (2^128) → Query → BitVec 256)
    (ω : Ω) (a s : Fin (2^128)) : ReaderGateP sz K V :=
  ReaderGateP.ofPlaced (D.Δ ω) (D.allSites ω) (D.Q ω) (D.zavail ω) (D.M ω) (D.hid ω) (D.vs ω)
    (D.fi ω) (D.vo ω) (D.un ω) (D.R ω) (D.U ω) (D.pl ω) (D.bg ω) (key a s) (Tf ω a s) (D.ho ω)
    (D.hb ω) (D.rs ω) (D.us ω)

theorem gate_Δ (D : GridData sz K V Ω) (Tf : Ω → Fin (2^128) → Fin (2^128) → Query → BitVec 256) :
    ∀ ω a s, (D.gate Tf ω a s).Δ = D.Δ ω := fun _ _ _ => rfl

theorem gate_sk (D : GridData sz K V Ω) (Tf : Ω → Fin (2^128) → Fin (2^128) → Query → BitVec 256) :
    ∀ ω a s, (D.gate Tf ω a s).sk = key a s := fun _ _ _ => rfl
end grid

#print axioms gateAt_of_decode
#print axioms fams4_disj
#print axioms cw_of_tw
#print axioms padQ_bg
#print axioms gate_sk
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
