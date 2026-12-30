import ReaderGridP2752
import ReaderPlaceFill2752
import SignLogInstalledGridRows2752

/-! A placed pair remains placed after exchange. Its destination supplies
the row contents and salt window of the capped signer. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open _root_.Alias29.U2752.Coupled (Adaptive destFull dest_same Cells dest fillFree exchange_fill)
open ShrincsGolf RiscvZkvm.Rv64
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Alias29.Contest.SaltWire (seed)
open Uniform2752.GiveUp.LogRows (ReadsGrid gridTape oracleAt installed_grid)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {sz : Sizes} {K V Ω : Type} {N : ℕ}

theorem placed_fixed (g : ReaderGateP sz K V) (q : Query) :
    placeT g.fams g.Δ g.bg g.sk g.T q = g.T q := by
  unfold placeT
  cases e : deepAt g.Δ q with
  | some c =>
    split
    · rename_i h
      exact (g.place.1 q c e h.1 h.2).symm
    · rfl
  | none =>
    cases eg : gateAt g.fams q with
    | some j =>
      split
      · rename_i h
        exact (g.place.2.1 q j eg h).symm
      · rfl
    | none =>
      split
      · rfl
      · rename_i h
        exact (g.place.2.2 q e eg h).symm

private theorem exchanged_place (g : ReaderGateP sz K V)
    (A : Adaptive (A := BitVec 256) (freeP g.fams g.Δ g.sk) N) (d : Tp N) :
    Place g.fams g.Δ g.bg g.sk (destFull A g.T d) ∧
      ∀ q, Gen g.sk q → destFull A g.T d q = g.T q := by
  have gd := gate_disj4 g.U g.R g.Q g.zavail g.M g.hid g.vs g.fi g.vo g.un g.pl g.Δ g.rs g.us
  apply (place_fill_iff g.fams g.Δ g.bg g.sk gd g.T (fun q _ => placed_fixed g q) _).mpr
  intro q off
  rw [placed_fixed g q]
  exact dest_same A g.T d (fun j e => off (A.inN d j q e))

private theorem exchanged_fill {F : Finset Query} (A : Adaptive (A := BitVec 256) F N)
    (T : Hash) (d : Tp N) :
    destFull A T d = fillFree T (dest A (fun c => T c.val) d) := by
  have restore : fillFree T (fun c : Cells F => T c.val) = T := by
    funext q
    unfold fillFree
    split <;> rfl
  exact (congrArg (fun f => destFull A f d) restore.symm).trans
    (exchange_fill A T (fun c => T c.val) d)

variable (Δ : Ω → Deep sz K) (d : Ω → Tp N) (t : Ω → Raw sz Bool)
  (x : Ω → K × Coord → Label)
  (G : Ω → Fin (2^128) → Fin (2^128) → ReaderGateP sz K V)
  (ω : Ω) (a b : Fin (2^128))

theorem gridDestP_fill :
    let g := G ω a b
    let A := sched (schema (Δ ω)).service (N0 (Δ ω) (N1 g.fams)) (t ω) (x ω)
      (key a b) (uses_schema (schema (Δ ω)))
    gridDestP Δ d t x G ω a b = fillFree g.T (dest A (fun c => g.T c.val) (d ω)) :=
  exchanged_fill (sched (schema (Δ ω)).service (N0 (Δ ω) (N1 (G ω a b).fams))
    (t ω) (x ω) (key a b) (uses_schema (schema (Δ ω)))) (G ω a b).T (d ω)

theorem gridDestP_placed (hd : (G ω a b).Δ = Δ ω) (hk : (G ω a b).sk = key a b) :
    let g := G ω a b
    let h := gridDestP Δ d t x G ω a b
    Place g.fams g.Δ g.bg g.sk h ∧ ∀ q, Gen g.sk q → h q = g.T q := by
  let g := G ω a b
  have r := exchanged_place g
    (sched (schema g.Δ).service (N0 g.Δ (N1 g.fams)) (t ω) (x ω) g.sk
      (uses_schema (schema g.Δ))) (d ω)
  dsimp only [gridDestP, destS]
  rw [← hd, ← hk]
  exact r

theorem gridDestP_installed {D : Finset Query} (s : MachineState) (n : ℕ)
    (hs : seed s ∈ D) (k : Fin 4) (p : Uniform2752.Digest.Place) :
    let h := gridDestP Δ d t x G ω a b
    ReadsGrid s D n h (oracleAt (i := k) (p := p) s n
      (fun e : D => h e.val) (gridTape s h) (fun j => h j.val.val)) :=
  installed_grid s n _ hs k p

#print axioms placed_fixed
#print axioms gridDestP_fill
#print axioms gridDestP_placed
#print axioms gridDestP_installed
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
