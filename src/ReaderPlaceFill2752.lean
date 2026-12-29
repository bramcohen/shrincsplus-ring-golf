import ReaderGateDisj2752
import Uniform2752ReaderExchange

/-!
# Placed tables are free assignments (the placement producer for `PreparedLeaf.installed_match`)

Fix the gate data `(fams, Δ, bg, sk)` with `GateDisj`, and the installed words `I`.  The free cells
are `freeP = Nfree (N0 Δ (N1 fams)) sk`: free deep cells and free gated cells, without the
genuine addresses.  `outside := placeT fams Δ bg sk I` is the canonical table with `I` at every
free or genuine cell.

* `place_fill_iff`: a table satisfies `Place` and agrees with `I` at the genuine addresses iff it
  equals `outside` off `freeP`.  This needs the compatibility `hI` (`placeT` keeps `I` at the
  genuine addresses), which `hI_of_seed` gives when no genuine address is a prescribed deep cell.
* `placeIndex`: the placed tables, as a subtype, are equivalent to the free assignments
  `Cells freeP → BitVec 256`, by restriction and `fillFree outside`.
* `placeIndex_read`: every placed table is `fillFree outside (placeIndex c)`.  So a readout of
  a completion is the readout of `fillFree outside` at its free assignment, which is the `before`
  form of `installed_match`.
* `sigmaIndex`: the same over a family of placements `P`, into `Σ p, Cells (freeP p) → BitVec 256`
  (`Assignments`).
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

section fill
variable {m : ℕ} (fams : Fin m → Family sz K) (Δ : Deep sz K) (bg : Query → BitVec 256)
  (sk : SecretKey) (gd : GateDisj fams Δ) (I : Query → BitVec 256)

/-- The free cells: free deep and free gated cells, without the genuine addresses. -/
abbrev freeP : Finset Query := Nfree (N0 Δ (N1 fams)) sk

include gd in
/-- `placeT` keeps `I` at the genuine addresses when none of them is a prescribed deep cell. -/
theorem hI_of_seed
    (hs : ∀ q c, Gen sk q → deepAt Δ q = some c → kind Δ c.1 = .seed ∨ c.2 ≠ gen Δ c.1) :
    ∀ q, Gen sk q → placeT fams Δ bg sk I q = I q := by
  intro q g
  unfold placeT
  cases e : deepAt Δ q with
  | some c =>
    have h : ¬ (kind Δ c.1 ≠ .seed ∧ c.2 = gen Δ c.1) := by
      rintro ⟨a, b⟩
      rcases hs q c g e with h | h
      · exact a h
      · exact h b
    exact if_neg h
  | none =>
    cases e' : gateAt fams q with
    | some s =>
      exfalso
      have f := (gd q s e').2
      rcases g with g | g
      · exact f (Or.inl g.1)
      · exact f (Or.inr g.2.1)
    | none => exact if_pos g

variable (hI : ∀ q, Gen sk q → placeT fams Δ bg sk I q = I q)

include gd hI in
theorem place_fill_iff (T : Query → BitVec 256) :
    (Place fams Δ bg sk T ∧ ∀ q, Gen sk q → T q = I q) ↔
      ∀ q, q ∉ freeP fams Δ sk → T q = placeT fams Δ bg sk I q := by
  constructor
  · rintro ⟨pc, hg⟩ q hq
    by_cases g : Gen sk q
    · rw [hg q g, hI q g]
    · have hN : q ∉ N0 Δ (N1 fams) := fun h => hq (Finset.mem_filter.mpr ⟨h, g⟩)
      have nd : ¬ FreeDeep Δ q := fun h => hN (Finset.mem_union_left _ ((mem_Ndeep Δ).mpr h))
      have ng : ¬ FreeGate fams q := fun h => hN (Finset.mem_union_right _ ((mem_N1 fams).mpr h))
      cases e : deepAt Δ q with
      | some c =>
        have hs : kind Δ c.1 ≠ .seed ∧ c.2 = gen Δ c.1 := by
          refine ⟨fun h => nd ⟨c, e, .inl h⟩, ?_⟩
          by_contra h
          exact nd ⟨c, e, .inr h⟩
        have hp : placeT fams Δ bg sk I q = Δ.D c.1 (Δ.U c.1) := by
          unfold placeT
          rw [e]
          exact if_pos hs
        rw [hp]
        exact pc.1 q c e hs.1 hs.2
      | none =>
        cases e' : gateAt fams q with
        | some s =>
          have ps : (fams s.1).Presc s.2 := by
            by_contra h
            exact ng ⟨s, e', h⟩
          have hp : placeT fams Δ bg sk I q = (fams s.1).word s.2 := by
            unfold placeT
            rw [e, e']
            exact if_pos ps
          rw [hp]
          exact pc.2.1 q s e' ps
        | none =>
          have hp : placeT fams Δ bg sk I q = bg q := by
            unfold placeT
            rw [e, e']
            exact if_neg g
          rw [hp]
          exact pc.2.2 q e e' g
  · intro H
    have off : ∀ q, q ∉ N0 Δ (N1 fams) → q ∉ freeP fams Δ sk :=
      fun q h hq => h (Finset.mem_filter.mp hq).1
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro q c e ns g'
      have n0 : q ∉ N0 Δ (N1 fams) := by
        apply not_mem_N0 fams Δ
        · rintro ⟨c', e', h'⟩
          rw [e] at e'
          cases e'
          rcases h' with h' | h'
          · exact ns h'
          · exact h' g'
        · rintro ⟨s, es, _⟩
          rw [(gd q s es).1] at e
          cases e
      rw [H q (off q n0)]
      unfold placeT
      rw [e]
      exact if_pos ⟨ns, g'⟩
    · intro q s e ps
      have n0 : q ∉ N0 Δ (N1 fams) := by
        apply not_mem_N0 fams Δ
        · rintro ⟨c, e', _⟩
          rw [(gd q s e).1] at e'
          cases e'
        · rintro ⟨s', e', np⟩
          rw [e] at e'
          cases e'
          exact np ps
      rw [H q (off q n0)]
      unfold placeT
      rw [(gd q s e).1, e]
      exact if_pos ps
    · intro q dn gn ng
      have n0 : q ∉ N0 Δ (N1 fams) := by
        apply not_mem_N0 fams Δ
        · rintro ⟨c, e', _⟩
          rw [dn] at e'
          cases e'
        · rintro ⟨s, e', _⟩
          rw [gn] at e'
          cases e'
      rw [H q (off q n0)]
      unfold placeT
      rw [dn, gn]
      exact if_neg ng
    · intro q g
      have hq : q ∉ freeP fams Δ sk := fun h => (Finset.mem_filter.mp h).2 g
      rw [H q hq, hI q g]

/-- The placed tables. -/
abbrev Placed : Type :=
  {T : Query → BitVec 256 // Place fams Δ bg sk T ∧ ∀ q, Gen sk q → T q = I q}

/-- Placed tables are free assignments. -/
def placeIndex : Placed fams Δ bg sk I ≃
    (Alias29.U2752.Coupled.Cells (freeP fams Δ sk) → BitVec 256) where
  toFun T c := T.1 c.1
  invFun w := ⟨Alias29.U2752.Coupled.fillFree (placeT fams Δ bg sk I) w,
    (place_fill_iff fams Δ bg sk gd I hI _).mpr fun q hq => by
      unfold Alias29.U2752.Coupled.fillFree
      rw [dif_neg hq]⟩
  left_inv T := by
    apply Subtype.ext
    funext q
    show Alias29.U2752.Coupled.fillFree (placeT fams Δ bg sk I) (fun c => T.1 c.1) q = T.1 q
    unfold Alias29.U2752.Coupled.fillFree
    by_cases h : q ∈ freeP fams Δ sk
    · rw [dif_pos h]
    · rw [dif_neg h]
      exact ((place_fill_iff fams Δ bg sk gd I hI T.1).mp T.2 q h).symm
  right_inv w := by
    funext c
    show Alias29.U2752.Coupled.fillFree (placeT fams Δ bg sk I) w c.1 = w c
    unfold Alias29.U2752.Coupled.fillFree
    rw [dif_pos c.2]

/-- Every placed table is `fillFree outside` at its free assignment. -/
theorem placeIndex_read (c : Placed fams Δ bg sk I) :
    c.1 = Alias29.U2752.Coupled.fillFree (placeT fams Δ bg sk I)
      (placeIndex fams Δ bg sk gd I hI c) :=
  (congrArg Subtype.val ((placeIndex fams Δ bg sk gd I hI).left_inv c)).symm
end fill

section family
variable {m : ℕ} {P : Type} (fams : P → Fin m → Family sz K) (Δ : P → Deep sz K)
  (bg : P → Query → BitVec 256) (sk : P → SecretKey) (gd : ∀ p, GateDisj (fams p) (Δ p))
  (I : P → Query → BitVec 256)
  (hI : ∀ p q, Gen (sk p) q → placeT (fams p) (Δ p) (bg p) (sk p) (I p) q = I p q)

/-- Over a family of placements: completions indexed by placement and free assignment. -/
def sigmaIndex : (Σ p, Placed (fams p) (Δ p) (bg p) (sk p) (I p)) ≃
    (Σ p, Alias29.U2752.Coupled.Cells (freeP (fams p) (Δ p) (sk p)) → BitVec 256) :=
  Equiv.sigmaCongrRight fun p => placeIndex (fams p) (Δ p) (bg p) (sk p) (gd p) (I p) (hI p)

theorem sigmaIndex_read (c : Σ p, Placed (fams p) (Δ p) (bg p) (sk p) (I p)) :
    c.2.1 = Alias29.U2752.Coupled.fillFree (placeT (fams c.1) (Δ c.1) (bg c.1) (sk c.1) (I c.1))
      (sigmaIndex fams Δ bg sk gd I hI c).2 :=
  placeIndex_read (fams c.1) (Δ c.1) (bg c.1) (sk c.1) (gd c.1) (I c.1) (hI c.1) c.2
end family

#print axioms place_fill_iff
#print axioms placeIndex
#print axioms placeIndex_read
#print axioms sigmaIndex_read
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
