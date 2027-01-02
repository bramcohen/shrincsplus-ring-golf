import ReaderMiddleProbe2752
import ReaderGrid2752

/-! ReaderMiddleProbe2752 §1. Observe an uncached decoded request before testing its value. -/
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

open Uniform2754.Compiler.Tape.ReaderService.Account
open Uniform2754.Calls.Wire (Ring)

variable (Δ : Deep sz K) (x : K × Coord → Label) {n : ℕ} (t : Raw sz Bool) (d : Tp n)
    {V : Type} (M : MData V) (hid : History sz → V → Prop) (i : ℕ)

def middleRead (p : History sz × Ring) : Prop :=
  ∃ (q : Query) (k : BitVec 256 → Raw sz Bool) (rel : K × Coord → Bool),
    Run ((schema Δ).service d) t x i = ((Raw.ask q k, p.1), rel) ∧
    cached q p.1 = none ∧ M.decode q = some p.2

theorem middleRead_unique {p p' : History sz × Ring}
    (h : middleRead Δ x t d M i p) (h' : middleRead Δ x t d M i p') : p = p' := by
  obtain ⟨q,k,rel,run,_,decoded⟩ := h
  obtain ⟨q',k',rel',run',_,decoded'⟩ := h'
  have same := congrArg Prod.fst (run.symm.trans run')
  have pair := Prod.mk.inj same
  have ask : Raw.ask q k = Raw.ask q' k' := pair.1
  cases ask
  exact Prod.ext pair.2 (Option.some.inj (decoded.symm.trans decoded'))

def middleRequest : Request sz V :=
  if h : ∃ p, middleRead Δ x t d M i p then
    ⟨True,M,hid,h.choose.1,h.choose.2⟩
  else
    ⟨False,M,hid,[],⟨0,0,0,0,0,0,0⟩⟩

theorem middleRequest_iff (P : History sz → Ring → Prop) :
    (let u := middleRequest Δ x t d M hid i
     u.active ∧ P u.es u.ring) ↔
      ∃ p, middleRead Δ x t d M i p ∧ P p.1 p.2 := by
  unfold middleRequest
  split
  next h =>
    refine ⟨fun hp => ⟨_,h.choose_spec,hp.2⟩,?_⟩
    rintro ⟨p,read,hp⟩
    have same := middleRead_unique Δ x t d M i h.choose_spec read
    exact ⟨trivial,by change P h.choose.1 h.choose.2; rw [same]; exact hp⟩
  next h =>
    exact iff_of_false (fun hp => hp.1) (fun ⟨p,read,_⟩ => h ⟨p,read⟩)

theorem middleRequest_fields :
    (middleRequest Δ x t d M hid i).M = M ∧
    (middleRequest Δ x t d M hid i).hid = hid := by
  unfold middleRequest
  split <;> exact ⟨rfl,rfl⟩

theorem middleRequest_succeeds :
    (middleRequest Δ x t d M hid i).succeeds ↔ HitMid Δ x t d M hid i := by
  obtain ⟨hm,hh⟩ := middleRequest_fields Δ x t d M hid i
  unfold Request.succeeds
  rw [hm,hh]
  refine (middleRequest_iff Δ x t d M hid i (M.Hit hid)).trans ?_
  constructor
  · rintro ⟨⟨es,r⟩,⟨q,k,rel,run,fresh,dec⟩,hit⟩
    exact ⟨q,k,es,rel,r,run,fresh,dec,hit⟩
  · rintro ⟨q,k,es,rel,r,run,fresh,dec,hit⟩
    exact ⟨(es,r),⟨q,k,rel,run,fresh,dec⟩,hit⟩

theorem middleRequest_exposes :
    (middleRequest Δ x t d M hid i).exposes ↔
      ∃ p, middleRead Δ x t d M i p ∧
        ∃ j v, selected M hid p.1 p.2 = some (j,v) ∧ hid p.1 j := by
  obtain ⟨hm,hh⟩ := middleRequest_fields Δ x t d M hid i
  unfold Request.exposes
  rw [hm,hh]
  exact middleRequest_iff Δ x t d M hid i
    (fun es r => ∃ j v, selected M hid es r = some (j,v) ∧ hid es j)

#print axioms middleRequest_succeeds
#print axioms middleRequest_exposes
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
