import Uniform2752InteriorMenuTrace
import Uniform2752InteriorBandFirstTerms
import Uniform2752InteriorBandRates

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
noncomputable section
open Uniform2752InteriorBandFirstTerms

def rowFront (R : Uniform2752InteriorBandRates.Rates) (f : Fin 8) : Front :=
  let p := R.front.getD f.val (0,0)
  ⟨p.1,p.2⟩

def frontLimit (k : Fin 3) (c : Case) :=
  c.2.1 + if k = 0 ∧ c.2.2 / 4 = 0 then 2 else 0

def frontQuote (k : Fin 3) (R : Case → Uniform2752InteriorBandRates.Rates)
    (c : Case) (u : Program.Trace State 11) : ℕ :=
  if h : c.2.2 / 4 < 12 then
    let s := vert u.1 u.2 ⟨c.2.2 / 4,h⟩
    (rowFront (R c) s.2.1).rate s.2.2.1.val (frontLimit k c)
  else 0

theorem frontQuote_trace {k : Fin 3} {q : ℕ}
    (R : Case → Uniform2752InteriorBandRates.Rates)
    {c : Case} (x : Desc k q) (date : c.2.2 = x.date.val) :
    let b : Fin 12 := ⟨x.date.val / 4, by omega⟩
    frontQuote k R c (trace c x) =
      (rowFront (R c) (flag x b.val)).rate (x.blockCenters b).val (frontLimit k c) := by
  intro b
  have h : c.2.2 / 4 < 12 := by omega
  have idx : (⟨c.2.2 / 4,h⟩ : Fin 12) = b := Fin.ext (congrArg (fun n : ℕ => n / 4) date)
  have v := trace_vertex x c b
  rw [frontQuote, dif_pos h]
  simp only [idx, v.2.1, v.2.2]

theorem front_allowance (p : Front) (n cap : ℕ) :
    p.early ≤ p.rate n cap + n ∧ p.late ≤ p.rate n cap + (n-cap) := by
  unfold Front.rate
  exact ⟨Nat.sub_le_iff_le_add.mp (le_max_left _ _),
    Nat.sub_le_iff_le_add.mp (le_max_right _ _)⟩

theorem traceRate_front {k : Fin 3} {q : ℕ} (lo : 4 ≤ q) (hi : q ≤ 28)
    (R : Case → Uniform2752InteriorBandRates.Rates)
    {a : Bucket q} {r : Ticket} {x : Desc k q} {c : Case}
    (hc : c ∈ cases selected k q)
    (hm : (descKey x).Matches selected k q c)
    {rate : Bucket q → Ticket → ℕ}
    (nz : (drawSource k q lo hi rate).family.mass x a r ≠ 0) :
    let b : Fin 12 := ⟨x.date.val / 4, by omega⟩
    traceRate k q lo hi (frontQuote k R) a r =
      (rowFront (R c) (flag x b.val)).rate (x.blockCenters b).val (frontLimit k c) :=
  (traceRate_eq lo hi (frontQuote k R) hc hm (R := rate) nz).trans
    (frontQuote_trace R (c := c) x hm.2.1)

#print axioms frontQuote_trace
#print axioms front_allowance
#print axioms traceRate_front
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
