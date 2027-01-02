import Uniform2752InteriorJointMenu
import Uniform2752InteriorParamFields
import Uniform2752InteriorBandFirstTerms

/-! JointTraceMenu2752. Fix the endpoint only after fixing the trace. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

open Uniform2752InteriorBandFirstTerms (Front)
set_option maxRecDepth 20000

variable {k : Fin 3} {q : ℕ} (lo : 4 ≤ q) (hi : q ≤ 28)
    (c : Case) (pick : Program.Trace State 11 → ℕ)

def traceMenu (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28)
    (c : Case) (pick : Program.Trace State 11 → ℕ)
    (a : Bucket q) (r : Ticket) : ℕ :=
  pick (trace c ((varyingSource k q lo hi (fun _ _ => 0)).family.data a r).base)

theorem dataAt (v : Bucket q → Ticket → ℕ) (a : Bucket q) (r : Ticket) :
    (varyingSource k q lo hi v).family.data a r =
      (fromTickets k q lo hi (menuAt q (v a r))).family.data a r := by
  rfl

theorem traceMass (u : Program.Trace State 11)
    (x : Desc k q) (hx : trace c x = u) (a : Bucket q) (r : Ticket) :
    (varyingSource k q lo hi (traceMenu k q lo hi c pick)).family.mass x a r =
      (fromTickets k q lo hi (menuAt q (pick u))).family.mass x a r := by
  let v := traceMenu k q lo hi c pick
  let D := (varyingSource k q lo hi (fun _ _ => 0)).family.data a r
  by_cases ht : trace c D.base = u
  · have e : v a r = pick u := congrArg pick ht
    have ed := dataAt (k := k) lo hi v a r
    rw [e] at ed
    unfold Family.mass
    rw [ed] <;> rfl
  · have zero (F : Family k q) (eq : (F.data a r).base = D.base) :
        F.mass x a r = 0 := by
      by_contra h
      apply ht
      rw [← eq, ← (support_fields h c).2.2]
      exact hx
    exact (zero _ (baseFixed (k := k) lo hi v a r)).trans
      (zero (fromTickets k q lo hi (menuAt q (pick u))).family rfl).symm

theorem traceSupported (u : Program.Trace State 11) :
    supported (varyingSource k q lo hi (traceMenu k q lo hi c pick)).family c u ↔
      supported (fromTickets k q lo hi (menuAt q (pick u))).family c u := by
  constructor <;> rintro ⟨x,hx,a,r,h⟩ <;> refine ⟨x,hx,a,r,?_⟩
  · rw [← traceMass lo hi c pick u x (mem_filter.mp hx).2 a r]
    exact h
  · rw [traceMass lo hi c pick u x (mem_filter.mp hx).2 a r]
    exact h

theorem traceSplit (u : Program.Trace State 11) {B : Fin 11 → Type} {Y : Type}
    (code : Desc k q → Bucket q → Ticket → ∀ i, B i)
    (pair : Desc k q → Bucket q → Ticket → Y) (z : ∀ i, B i) (y : Y) :
    splitDraw (varyingSource k q lo hi (traceMenu k q lo hi c pick)).family c u code pair z y =
      splitDraw (fromTickets k q lo hi (menuAt q (pick u))).family c u code pair z y := by
  funext a r
  simp only [splitDraw,sum_filter]
  refine sum_congr rfl fun x hx => ?_
  simp only [traceMass lo hi c pick u x (mem_filter.mp hx).2 a r]

theorem quoteTrace {u : Program.Trace State 11}
    {g : ℕ → ℚ} {w : ℕ → State → State → ℚ}
    {B : Fin 11 → Type} [∀ i, Fintype (B i)]
    (d : Quoted (fromTickets k q lo hi (menuAt q (pick u))) c u g w B) :
    Nonempty (Quoted (varyingSource k q lo hi (traceMenu k q lo hi c pick)) c u g w B) := by
  refine ⟨⟨d.law,d.fit,d.code,?_⟩⟩
  intro z initial h o
  rw [traceSplit lo hi c pick u d.code (pairOf (offsets k)) z (initial,o)]
  exact d.price z initial h o

def pickFront (b : Fin 12) (front : Fin 8 → Front) (cap : ℕ)
    (endpoint : ℕ → ℕ) (u : Program.Trace State 11) :=
  let s := vert u.1 u.2 b
  endpoint ((front s.2.1).rate s.2.2.1.val cap)

theorem pickFront_trace (b : Fin 12) (front : Fin 8 → Front) (cap : ℕ)
    (endpoint : ℕ → ℕ) (x : Desc k q) :
    pickFront b front cap endpoint (trace c x) =
      endpoint ((front (flag x b.val)).rate (x.blockCenters b).val cap) := by
  obtain ⟨_,hf,hn⟩ := trace_vertex x c b
  simp only [pickFront,hf,hn]

theorem endpointResidual (F : Front) (n cap i v : ℕ) (h : F.rate n cap ≤ v) :
    F.early - n - i ≤ v - i ∧ F.late - (n - cap) - i ≤ v - i := by
  unfold Uniform2752InteriorBandFirstTerms.Front.rate at h
  omega

#print axioms dataAt
#print axioms traceMass
#print axioms traceSupported
#print axioms traceSplit
#print axioms quoteTrace
#print axioms pickFront_trace
#print axioms endpointResidual
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
