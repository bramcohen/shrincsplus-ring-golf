import Uniform2752NonceSnapshot

/-! Preserve only the fields used by the four input tests. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {K V M : Type} (w : Trial K)
open Channel _root_.Alias29.TableRun Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary Windows RateAudit Counter92 Channel.Live
open Uniform2754.Calls.Wire (Ring)
variable {p : P} {loc : Query → P} {u : ℕ}
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
variable {Ω C : Type} {N : ℕ} {D : Finset Query}
    {B : Draw Ω K V N D} {ω : {o // B.usable o}} {i j : Half}
    {v : Trial K} {a : VisitWitness v D C p}

structure SameSlot (d e : GateView K V) (r : Ring) : Prop where
  kind : d.md.kind r = e.md.kind r
  unary : d.md.kind r = .unary → d.md.selU r = e.md.selU r
  label : d.md.kind r = .unary → ∀ a, d.md.selU r = some a →
    d.md.val a = e.md.val a ∧ ∀ es, d.hid es a ↔ e.hid es a
  child : d.md.kind r = .half → ∀ b, d.md.sel r b = e.md.sel r b
  pair : d.md.kind r = .half → ∀ b, let a := d.md.sel r b
    d.md.val a = e.md.val a ∧ d.md.E a = e.md.E a ∧ ∀ es, d.hid es a ↔ e.hid es a

variable {d e : GateView K V}

theorem SameSlot.hit {r : Ring} (s : SameSlot d e r) (es : History CappedWriter.size)
    (test : d.md.Hit d.hid es r) : e.md.Hit e.hid es r := by
  unfold MData.Hit at test ⊢
  rw [← s.kind]
  cases k : d.md.kind r with
  | none => rw [k] at test; exact test
  | unary =>
    rw [k] at test
    obtain ⟨a,sel,hide,val⟩ := test
    obtain ⟨eq,iff⟩ := s.label k a sel
    exact ⟨a,(s.unary k).symm.trans sel,(iff es).mp hide,val.trans eq⟩
  | half =>
    rw [k] at test
    have eq (b : Bool) : d.md.val (d.md.sel r b) = e.md.val (e.md.sel r b) := by
      rw [← s.child k b]
      exact (s.pair k b).1
    have same (b : Bool) : d.md.Elig d.hid es r b ↔ e.md.Elig e.hid es r b := by
      unfold MData.Elig
      rw [← s.child k b,(s.pair k b).2.1,(s.pair k b).2.2 es]
    rcases test with ⟨a,b⟩|⟨a,b,c⟩
    · exact .inl ⟨(same false).mp a,b.trans (eq false)⟩
    · exact .inr ⟨mt (same false).mpr a,(same true).mp b,c.trans (eq true)⟩

structure SameFields (loc : Query → P) (p : P) (d e : GateView K V) : Prop where
  deep : deepAt d.Δ = deepAt e.Δ
  missing : miss d.Δ = miss e.Δ
  labels : d.Δ.U = e.Δ.U
  quarter : d.Q.decode = e.Q.decode
  zeros : d.Q.zeros = e.Q.zeros
  values : d.Q.Z = e.Q.Z
  available : d.release = e.release
  cells : ∀ q, d.up.chain q → q ∈ e.up.cells
  chain : d.up.chain = e.up.chain
  give : ∀ q, d.up.chain q → ∀ es, d.up.uavail es q = e.up.uavail es q
  operand : ∀ q ∈ d.up.cells, d.up.chain q →
    d.up.liveOp q = e.up.liveOp q ∧ d.up.liveLab q = e.up.liveLab q
  middle : ∀ q, loc q ≠ p → d.md.decode q = e.md.decode q
  slot : ∀ q, loc q ≠ p → ∀ r, d.md.decode q = some r → SameSlot d e r

theorem SameFields.hit (s : SameFields loc p d e) {q : Query} {es : History CappedWriter.size}
    (test : d.hit loc p q es) : e.hit loc p q es := by
  rcases test with ⟨c,μ,dc,missing⟩|⟨r,dc,hit⟩|⟨mem,chain,give,op⟩|⟨ne,r,dc,hit⟩
  · rw [s.deep] at dc
    rw [s.missing,s.labels] at missing
    exact .inl ⟨c,μ,dc,missing⟩
  · rw [s.quarter] at dc
    unfold QData.Hit at hit
    rw [s.zeros,s.values,s.available] at hit
    exact .inr (.inl ⟨r,dc,hit⟩)
  · obtain ⟨a,b⟩ := s.operand q mem chain
    have member := s.cells q chain
    rw [s.give q chain es] at give
    rw [s.chain] at chain
    exact .inr (.inr (.inl ⟨member,chain,give,a.symm.trans (op.trans b)⟩))
  · exact .inr (.inr (.inr ⟨ne,r,(s.middle q ne).symm.trans dc,(s.slot q ne r dc).hit es hit⟩))

#print axioms SameSlot.hit
#print axioms SameFields.hit
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
