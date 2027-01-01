import ReaderGateDisj2752
import ReaderGridP2752

/-! Framed queries survive the destination exchange. See
SignLogReaderJoint2752, placed background. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.LogStep
open _root_.Alias29.U2752.Coupled (dest_same)
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (msg words)
open Short2755.Primary.RootGame.Counter92 (Salt)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

theorem low (r : Short2755.Primary.RootGame.Counter92.Salt) (m : Message) : (msg r m).2.toNat % 256 = 3 := by
  have w : unpackWord (msg r m).2 0 = 3 :=
    query_word 1 (by decide) (words r m) (j := 0) (by decide)
  have e := congrArg (fun a => a.toNat % 256) w
  unfold unpackWord at e
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mod_mod_of_dvd _ (by norm_num)] at e
  exact e

attribute [local irreducible] msg

variable {sz : Sizes} {K V Ω : Type} {N : Nat}

theorem framed_preserved (g : ReaderGateP sz K V) (t : Raw sz Bool) (x : K × Coord → Label)
    (d : Tp N) (r : Short2755.Primary.RootGame.Counter92.Salt) (m : Message)
    (hr : msg r m ∉ g.R.cells) (hu : msg r m ∉ g.U.cells) :
    destS (schema g.Δ) (N0 g.Δ (N1 g.fams)) t x g.sk g.T d (msg r m) = g.Δ.bg (msg r m) := by
  have l := low r m
  have sh : Shape (msg r m) := Or.inr (Or.inl (by omega))
  have dn := (shape_disj g.Δ sh).1
  have gn : gateAt g.fams (msg r m) = none :=
    gate_none_low g.U g.R g.Q g.zavail g.M g.hid g.vs g.fi g.vo g.un g.pl (by omega) hr hu
  have outside : msg r m ∉ N0 g.Δ (N1 g.fams) := by
    apply not_mem_N0
    · rintro ⟨_,e,_⟩
      rw [dn] at e
      cases e
    · rintro ⟨_,e,_⟩
      rw [gn] at e
      cases e
  rw [g.hb]
  refine Eq.trans ?_ (low_bg g.U g.R g.Q g.zavail g.M g.hid g.vs g.fi g.vo g.un g.pl
    g.T g.Δ g.bg g.sk g.place (.inr l) hr hu)
  let A := sched (n := N) (schema g.Δ).service (N0 g.Δ (N1 g.fams)) t x g.sk (uses_schema (schema g.Δ))
  refine dest_same A g.T d ?_
  intro j e
  exact outside (Finset.mem_filter.mp (A.inN d j _ e)).1

theorem gridWord (Δ : Ω → Deep sz K) (d : Ω → Tp N) (t : Ω → Raw sz Bool)
    (x : Ω → K × Coord → Label) (G : Ω → Fin (2^128) → Fin (2^128) → ReaderGateP sz K V)
    (ω : Ω) (a s : Fin (2^128)) (hd : (G ω a s).Δ = Δ ω) (hk : (G ω a s).sk = key a s)
    (r : Short2755.Primary.RootGame.Counter92.Salt) (m : Message)
    (hr : msg r m ∉ (G ω a s).R.cells) (hu : msg r m ∉ (G ω a s).U.cells) :
    gridDestP Δ d t x G ω a s (msg r m) = (Δ ω).bg (msg r m) := by
  have e := framed_preserved (G ω a s) (t ω) (x ω) (d ω) r m hr hu
  rw [hd,hk] at e
  exact e

#print axioms low
#print axioms framed_preserved
#print axioms gridWord
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.LogStep
