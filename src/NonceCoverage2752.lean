import ReaderMiddleGate2752
import ReaderGridP2752
import Uniform2752ReaderPhysicalSite

/-! NonceCoverage2752.md. Physical decoding covers every nonce, independently
of whether it is prescribed. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open ShrincsGolf
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls.Wire (Ring widen)
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.ReaderService
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000
set_option exponentiation.threshold 550

namespace Physical
variable {sz : Sizes} {V K : Type}

theorem nonce_bounds {z a b n : ℕ} (hz : z < n) (ha : a < 2) (hb : b < 2)
    (hn : n ≤ 64) : 4*z+2*a+b < 4*n ∧ 4*z+2*a+b < 256 := by omega

theorem quarter_decode (Q : QData) (shape : Q.isQ = isQuarter)
    (r : Ring) (ok : isQuarter r) : Q.decode (ringQuery r) = some r := by
  have h : Q.isQ r := shape.symm ▸ ok
  unfold QData.decode
  rw [dif_pos ⟨r,h,rfl,(ringQuery_val r).symm⟩]
  congr 1
  generalize_proofs hx
  obtain ⟨-, -, hv⟩ := hx.choose_spec
  exact Ring.unique (hv.trans (ringQuery_val r))

abbrev top (p : P) (i : Fin 256) (v : Fin 5) (x y : Uniform2754.Calls.Wire.Label) :=
  Uniform2754.Calls.Wire.quarter (widen (packed p)) i v x y

theorem Data.all_five (d : Data sz V) (p : P) (i : Fin 256) (hi : i.val < 4 * owners p)
    (v : Fin 5) (x y : Uniform2754.Calls.Wire.Label) :
    gateAt d.gates (ringQuery (top p i v x y)) = some ⟨0,top p i v x y⟩ :=
  gateAt_of_decode d.gates d.disjoint (k := 0) (c := top p i v x y)
    (quarter_decode d.Q rfl _ (quarter_ok p i hi v x y))

theorem Data.all_five_replay (d : Data sz V) (o : Message → Lookup)
    (p : P) (i : Fin 256) (hi : i.val < 4 * owners p)
    (v : Fin 5) (x y : Uniform2754.Calls.Wire.Label) :
    gateAt (d.fs o) (ringQuery (top p i v x y)) = some ⟨0,top p i v x y⟩ :=
  d.all_five p i hi v x y

open Channel _root_.Alias29.TableRun Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary Windows RateAudit Counter92 Channel.Live

theorem first_read (G : ReaderGateP sz K V) (shape : G.Q.isQ = isQuarter)
    (apart : FamDisj G.fams) (Δ : Deep sz K) (x : K × Coord → Label)
    {n : ℕ} (t : Raw sz Bool) (d : Tp n) (i : ℕ)
    (r : Ring) (ok : isQuarter r) (k : BitVec 256 → Raw sz Bool)
    (es : History sz) (rel : K × Coord → Bool)
    (run : Run ((schema Δ).service d) t x i = ((Raw.ask (ringQuery r) k,es),rel))
    (fresh : cached (ringQuery r) es = none)
    (missing : G.zavail es (G.Q.zeros r).1 = false)
    (genuine : r.x = G.Q.Z (G.Q.zeros r).1) :
    InputEvent Δ x t d (OtherEvent G.fams Δ x t d) i := by
  have gate := gateAt_of_decode G.fams apart (k := 0) (c := r) (q := ringQuery r)
    (quarter_decode G.Q shape r ok)
  refine Or.inr ⟨ringQuery r,k,es,rel,⟨0,r⟩,run,fresh,gate,?_⟩
  change G.Q.Hit G.zavail es r
  exact Or.inl ⟨missing,genuine⟩

#print axioms nonce_bounds
#print axioms quarter_decode
#print axioms Data.all_five
#print axioms Data.all_five_replay
#print axioms first_read
end Physical
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
