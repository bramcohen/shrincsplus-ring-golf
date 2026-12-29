import ReaderGrid2752

/-! The middle gate on deleted cells (R7, referee precision on B3).

`MData.decode` admits only unary and half kinds, so a deleted middle cell (`kind = .none`) leaves
the middle gate.  Here:
* `mdecode_live`, `mdecode_deleted`: at its own query a live ring decodes to itself and a deleted
  ring decodes to nothing (packets are unique by `Ring.unique`).
* `hit_live`: a middle test fires only at a live kind (`MData.Hit` is `False` at `.none`).
* `physMid_hit`: **no lost physical hit.**  A first read at `ringQuery r` with `M.Hit` for any ring
  `r`, deleted or not, is a `HitMid`, so the reclassification drops no paid middle hit.
* `gate_deleted`: a gated cell at a deleted ring's query is never in the middle family.
* `deleted_background`: if no quarter, recorded or upper cell sits there either, the query is
  ungated, so `hT` of the gate (at a non-deep, non-installed query) gives `T₀ = bg`: the deleted
  cell is background.  With `background_off` the actual table answers the same.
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

section middle
variable {V : Type} (M : MData V) (hid : History sz → V → Prop)

theorem ringQuery_val (r : Uniform2754.Calls.Wire.Ring) : (ringQuery r).2.toNat = r.packet := by
  unfold ringQuery
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Uniform2754.Calls.Wire.Ring.bound r)

theorem mdecode_live (r : Uniform2754.Calls.Wire.Ring) (h : M.kind r = .unary ∨ M.kind r = .half) :
    M.decode (ringQuery r) = some r := by
  unfold MData.decode
  rw [dif_pos ⟨r, h, rfl, (ringQuery_val r).symm⟩]
  congr 1
  generalize_proofs hx
  obtain ⟨-, -, hv⟩ := hx.choose_spec
  rw [ringQuery_val] at hv
  exact Uniform2754.Calls.Wire.Ring.unique hv

theorem mdecode_deleted (r : Uniform2754.Calls.Wire.Ring) (h : M.kind r = .none) : M.decode (ringQuery r) = none := by
  unfold MData.decode
  rw [dif_neg]
  rintro ⟨r', k, -, hv⟩
  rw [ringQuery_val] at hv
  rw [Uniform2754.Calls.Wire.Ring.unique hv] at k
  rcases k with k | k <;> rw [h] at k <;> cases k

theorem hit_live {es : History sz} {r : Uniform2754.Calls.Wire.Ring} (h : M.Hit hid es r) :
    M.kind r = .unary ∨ M.kind r = .half := by
  cases e : M.kind r with
  | unary => exact .inl rfl
  | half => exact .inr rfl
  | none =>
    unfold MData.Hit at h
    rw [e] at h
    exact False.elim h

/-- No lost physical hit. -/
theorem physMid_hit (Δ : Deep sz K) (x : K × Coord → Label) {n : ℕ} (t : Raw sz Bool) (d : Tp n)
    (i : ℕ)
    (e : ∃ (k : BitVec 256 → Raw sz Bool) (es : History sz) (rel : K × Coord → Bool) (r : _),
      Run ((schema Δ).service d) t x i = ((Raw.ask (ringQuery r) k, es), rel) ∧
      cached (ringQuery r) es = none ∧ M.Hit hid es r) :
    HitMid Δ x t d M hid i := by
  obtain ⟨k, es, rel, r, hz, cn, hit⟩ := e
  exact ⟨ringQuery r, k, es, rel, r, hz, cn, mdecode_live M r (hit_live M hid hit), hit⟩

end middle

section gate
variable (U : UData sz) {V : Type} (R : RData) (Q : QData) (zavail : History sz → Loc → Bool)
  (M : MData V) (hid : History sz → V → Prop) (vs : VarSel M) (fi : FixedIn M) (vo : ValOut M)
  (un : UniqueM M) (pl : PhysLive U)

theorem gate_deleted (r : Uniform2754.Calls.Wire.Ring) (h : M.kind r = .none)
    (s : GCell (fams4 (K := K) U R Q zavail M hid vs fi vo un pl))
    (e : gateAt (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) (ringQuery r) = some s) :
    s.1 ≠ 1 := by
  intro h1
  have dc := gateAt_some _ e
  obtain ⟨kk, c⟩ := s
  simp only at h1 dc
  match kk, c, dc, h1 with
  | ⟨0, _⟩, _, _, h1 => exact absurd (congrArg Fin.val h1) (by decide)
  | ⟨1, _⟩, c, dc, _ =>
    have d : M.decode (ringQuery r) = some c := dc
    rw [mdecode_deleted M r h] at d
    cases d
  | ⟨2, _⟩, _, _, h1 => exact absurd (congrArg Fin.val h1) (by decide)
  | ⟨3, _⟩, _, _, h1 => exact absurd (congrArg Fin.val h1) (by decide)

theorem deleted_background (r : Uniform2754.Calls.Wire.Ring) (h : M.kind r = .none)
    (hq : Q.decode (ringQuery r) = none) (hr : ringQuery r ∉ R.cells) (hu : ringQuery r ∉ U.cells) :
    gateAt (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) (ringQuery r) = none := by
  cases e : gateAt (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) (ringQuery r) with
  | none => rfl
  | some s =>
    exfalso
    have dc := gateAt_some _ e
    obtain ⟨kk, c⟩ := s
    simp only at dc
    match kk, c, dc with
    | ⟨0, _⟩, c, dc =>
      have d : Q.decode (ringQuery r) = some c := dc
      rw [hq] at d; cases d
    | ⟨1, _⟩, c, dc =>
      have d : M.decode (ringQuery r) = some c := dc
      rw [mdecode_deleted M r h] at d; cases d
    | ⟨2, _⟩, c, dc =>
      change (@dite _ (ringQuery r ∈ R.cells) (Classical.propDecidable _) (fun h => some ⟨_, h⟩)
        (fun _ => none)) = some c at dc
      rw [dif_neg hr] at dc; cases dc
    | ⟨3, _⟩, c, dc =>
      change (@dite _ (ringQuery r ∈ U.cells) (Classical.propDecidable _) (fun h => some ⟨_, h⟩)
        (fun _ => none)) = some c at dc
      rw [dif_neg hu] at dc; cases dc

end gate

/-- A deleted middle cell with no other family cell is background in the gate's model table. -/
theorem deleted_T0 {V : Type} (G : ReaderGateOff sz K V) (r : Uniform2754.Calls.Wire.Ring) (h : G.M.kind r = .none)
    (hq : G.Q.decode (ringQuery r) = none) (hr : ringQuery r ∉ G.R.cells)
    (hu : ringQuery r ∉ G.U.cells) (dn : deepAt G.Δ (ringQuery r) = none)
    (ni : ¬ G.Inst (ringQuery r)) : G.T₀ (ringQuery r) = G.bg (ringQuery r) :=
  G.hT _ dn (deleted_background (K := K) G.U G.R G.Q G.zavail G.M G.hid G.vs G.fi G.vo G.un G.pl
    r h hq hr hu) ni

#print axioms mdecode_live
#print axioms mdecode_deleted
#print axioms physMid_hit
#print axioms gate_deleted
#print axioms deleted_T0
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed

