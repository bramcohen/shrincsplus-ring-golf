import RootEarlyRest
import RootDistinctTape
namespace Short2755.Primary.RootGame
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open Grid.Join.CoverageSplit.RootInactive (both)
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]
namespace Distinct

structure Layout (J K : Type) [Fintype J] [Fintype K] where
  ν : Law K
  cls : J → Fin 3
  sets : K → Finset J
  mass : K → ℚ
  draws : K → Law J
  live : ∀ k j, j ∈ sets k → (draws k).wt j = rate (mass k) (cls j)
  weights : ∀ k, Zm ≤ mass k ∧ mass k ≤ Z
  counts : ∀ k (t : Fin 3), npos t ≤ Distinct.count cls (sets k) t + missing t ∧
    Distinct.count cls (sets k) t ≤ npos t

def Fits (L : Layout J K) (μ : Law I) (r : Row) (v : J → I → ℚ) : Prop :=
  ∃ f : Fin 3 → ℕ → ℚ, (∀ t, Good (f t)) ∧
    (∀ j, μ.ev (v j) = L.ν.ev fun k => roll (L.draws k)
      (fun t => masked L.cls L.sets f k j (t j)) (2^40+r.cap) (fun _ => 0)) ∧
    ∀ j l, j ≠ l → μ.ev (fun i => v j i * v l i) ≤
      L.ν.ev (fun k => roll (L.draws k)
        (fun t => masked L.cls L.sets f k j (t j) * masked L.cls L.sets f k l (t l))
        (2^40+r.cap) (fun _ => 0))

theorem Fits.bound {L : Layout J K} {μ : Law I} {r : Row} {v : J → I → ℚ}
    (h : Fits L μ r v) (hr : r ∈ tightTable) :
    pairs μ v ≤ (1+1/10^6)*(μ.ev (sumAt v))^2 := by
  obtain ⟨f,g,m,b⟩ := h
  exact tape μ L.ν v r hr L.cls L.sets L.mass f L.weights L.counts g L.draws L.live m b
end Distinct

structure Inputs (L : Distinct.Layout J K)
    {q : ℕ} (a : Trial I q) (p : ℚ) (w : Row) (z : ℚ)
    (x : J → I → ℚ) (other b : I → ℚ) : Prop where
  light : a.light = sumAt (litAt x)
  extra : a.extra = paidAt x z other
  nn : ∀ j i, 0 ≤ x j i
  law : Counts a.tape.toLaw w x
  cover : ∀ i, a.tape.mx i ≤ max Alt131.c (a.light i) + a.extra i
  high : a.tape.ev other ≤ acc*Cap.U w + Cap.F w
  reduction : ∃ (y : ℕ) (f : ℕ → Fin 5 → ℚ) (out residual : I → ℚ),
    (∀ u j, 0 ≤ f u j) ∧ p ≤ uniform y f ∧
    Alt131.Bucket.rectangle f ≤ a.tape.ev out ∧
    (∀ i, out i ≤ upper a w residual i) ∧ a.tape.ev residual ≤ leftOver q

  clipped : Distinct.Fits L a.tape.toLaw w (litAt x)
  raw : Distinct.Fits L a.tape.toLaw w x
  comparison : ∀ i, (a.earlyScore i)^2 * scale^2 ≤ (sumAt x i)^2 + b i
  remainder : both w spill + 251/1000 + a.tape.ev b ≤ 694/1000*(w.second*scale^2)

theorem bind {q : ℕ} {a : Trial I q} {p z : ℚ} {w : Row}
    {L : Distinct.Layout J K} {x : J → I → ℚ} {other b : I → ℚ}
    {plan : Ledger.Combined.Plan} (hw : w ∈ tightTable) (hz : 0 ≤ z)
    (num : bounded w plan z) (h : Inputs L a p w z x other b) :
    Witness a p w z x other := by
  refine ⟨h.light,h.extra,h.nn,h.law,h.cover,?_,h.high,?_,h.reduction⟩
  · rw [h.light]
    exact h.clipped.bound hw
  · exact reduced a hw h.law h.nn hz num b h.comparison (h.raw.bound hw) h.remainder
#print axioms bind

theorem finishFromInputs (q : ℕ) (lo : 761376 ≤ q) (hi : q ≤ 2^127) (p : ℚ)
    (plan : Row → Ledger.Combined.Plan) (z : Row → ℚ)
    (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (num : ∀ w ∈ tightTable, bounded w (plan w) (z w))
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      ∃ (A B C : Type) (fa : Fintype A) (fb : Fintype B) (fc : Fintype C) (_db : DecidableEq B)
        (L : @Distinct.Layout B C fb fc) (a : @Trial A fa q) (x : B → A → ℚ) (other b : A → ℚ),
        Inputs L a p w (z w) x other b) :
    p ≤ q * (Flex.tighter/2^127) := by
  apply finish q lo hi p plan z pos num
  intro w hw l h
  obtain ⟨A,B,C,fa,fb,fc,db,L,a,x,other,b,t⟩ := game w hw l h
  exact ⟨A,B,fa,fb,db,a,x,other,bind hw (pos w hw) (num w hw) t⟩
#print axioms finishFromInputs
end
end Short2755.Primary.RootGame
