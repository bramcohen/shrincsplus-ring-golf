import SignLogSlice2752
import SignLogOfferLoop2752
import StepsVerificationPaths
import SignLogCapEngine2752

/-! The lower search runs inside the signer words [0x3954, 0x5420): the
three capped engines and the indexed routines. No stop address of any layer lies
there, so an ordinary run on the window slice is an ordinary run of the
signer that cannot stop, and it gives the path half of a `Span`.
See docs/reduction/SignLogCapSearch2752.md. -/

namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
open PathWindow (slice slice_at slice_run Quiet)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

def window : List (BitVec 32) := (image.code.drop 2645).take 1715

theorem window_length : window.length = 1715 := by decide

theorem window_at : CodeAt image 0x3954 window :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev W := slice 0x3954 window


theorem window_self : CodeAt W 0x3954 window :=
  slice_at (by decide) (by decide) (by decide)

/-- Any block of the window, at its own address. -/
theorem window_sub (i n : Nat) (fit : i + n ≤ 1715) :
    CodeAt W (0x3954 + BitVec.ofNat 64 (4*i)) ((window.drop i).take n) :=
  CodeAt.sub window_self i n (window_length ▸ fit)

/-- The capped HT2 engine on the window. -/
theorem engine_W : CodeAt W 0x4f2c CapEngine.engine := by
  have e : (window.drop 1398).take 317 = CapEngine.engine := by decide
  have a := window_sub 1398 317 (by decide)
  rw [e] at a
  exact a

theorem clear (l : Layer) (u : MachineState) (lo : (0x3954 : Word).toNat ≤ u.pc.toNat)
    (hi : u.pc.toNat < (0x3954 : Word).toNat + 4 * window.length) : ¬ stop l u := by
  rw [window_length] at hi
  change 0x3954 ≤ u.pc.toNat at lo
  change u.pc.toNat < 0x3954 + 4*1715 at hi
  rintro (e|e|e) <;> rw [e] at lo <;> cases l <;> exact absurd lo (by decide)

variable {h : Hash} {l : Layer} {s t : MachineState} {n c : Nat}

private theorem quiet_path {cut : MachineState → Prop} (q : Quiet image cut s t n) :
    Prefix image h cut s t n ∧ TracePrefix h cut s t n [] := by
  induction q with
  | refl => exact ⟨Prefix.refl,TracePrefix.refl⟩
  | step go op step _ ih =>
    refine ⟨?_,?_⟩
    · have := (Prefix.ordinary (h := h) go op step).trans ih.1
      rwa [Nat.add_comm] at this
    · have := (TracePrefix.ordinary (h := h) go op step).trans ih.2
      rwa [Nat.add_comm] at this

/-- An ordinary run on the window is a signer run with no stop and no query. -/
theorem lift (run : Steps W s n c t) :
    Steps image s n c t ∧ Prefix image h (stop l) s t n ∧ TracePrefix h (stop l) s t n [] := by
  obtain ⟨real,q⟩ := slice_run window_at (clear l) run
  exact ⟨real,quiet_path q⟩

/-- A window run ending in a state that continues a span. -/
theorem lift_span {u : MachineState} {b o f : Nat} (run : Steps W s n c t)
    (rest : Span h l t u b o f) : Span h l s u b (c+o) (c+f) := by
  obtain ⟨real,pre,tr⟩ := lift (h := h) (l := l) run
  obtain ⟨m,qs,a,r,hm⟩ := rest.path
  refine ⟨.steps real rest.fixed,_,_,pre.trans a,tr.trans r,?_⟩
  have := real.le_cycles
  omega

/-- The empty span. -/
theorem span_here : Span h l s s 0 0 0 :=
  ⟨.next rfl,0,[],Prefix.refl,TracePrefix.refl,le_rfl⟩

#print axioms window_at
#print axioms window_sub
#print axioms engine_W
#print axioms clear
#print axioms lift
#print axioms lift_span
#print axioms span_here
end Alias29.U2752.SignerLog.Scan.Offers
