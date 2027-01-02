import Uniform2752InteriorParamFields

/-! Guard specialization of Step E. See InteriorSeeded2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Bands.Arrival
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
variable {k : Fin 3} {q : ℕ} {F : Family k q} {c : Case}
    {u : Program.Trace State 11} {x : Desc k q} {a : Bucket q} {r : Ticket}
variable {B : Fin 11 → Type} [∀ i, Fintype (B i)]
    {g : ℕ → ℚ} {w : ℕ → State → State → ℚ}

def finalState (u : Program.Trace State 11) := vert u.1 u.2 (Fin.last 11)

def guardStrings (fields : DrawBounds F) (live : supported F c u)
    (offset : Bucket q → Ticket → Fin q → Fin 6)
    (law : ∀ i, StringLaw (B i))
    (fit : ∀ i, (law i).price ≤ rowWeight u (program (16*2^k.val) q (guardRate g) w) i)
    (code : Desc k q → Bucket q → Ticket → ∀ i, B i)
    (price : ∀ z : ∀ i, B i, ∀ S ∈ powersetCard u.1.2.2.1.val (univ : Finset (Fin q)),
      ∀ o : Offsets, ∃ cost,
        TokenSlice k (splitDraw F c u code (pairOf offset) z (S,o)) cost ∧
        cost ≤ ((16*2^k.val-1 : ℕ) : ℚ)^(q-u.1.2.2.1.val) *
          guardCost (g (finalState u).2.1.val) (finalState u).2.2.1.val o *
            ∏ i, (law i).weight (z i)) :
    StringData F c u (16*2^k.val) (guardRate g) w B Offsets where
  law := law
  fit := fit
  code := code
  pair := pairOf offset
  guards := univ
  weight := guardCost (g (finalState u).2.1.val) (finalState u).2.2.1.val
  guardCap := guard_fit g _ (terminal_good fields live)
  into _ mem _ _ nz := pair_mem fields offset mem nz
  price z x hx := price z x.1 (mem_product.mp hx).1 x.2

theorem guardRate_nonneg (pos : ∀ f, 0 ≤ g f) (f n : ℕ) : 0 ≤ guardRate g f n := by
  unfold guardRate
  refine sum_nonneg fun h _ => mul_nonneg (Nat.cast_nonneg _) ?_
  unfold guardUnit
  exact div_nonneg (pow_nonneg (pos f) _) (by positivity)

theorem guardedStep (pos : ∀ f, 0 ≤ g f) (nn : ∀ b s x, b < 11 → 0 ≤ w b s x)
    (data : ∀ v : Program.Trace State 11, supported F c v →
      ∃ (A : Fin 11 → Type) (_ : ∀ i, Fintype (A i)),
        Nonempty (StringData F c v (16*2^k.val) (guardRate g) w A Offsets))
    (v : Program.Trace State 11) :
    (∑ t ∈ F.toPaths.members selected c with trace c t = v, fee F t) ≤
      (program (16*2^k.val) q (guardRate g) w).charge v := by
  refine stepE (guardRate_nonneg pos) nn (rowsAtStrings ?_) v
  intro t live
  obtain ⟨A,fin,d⟩ := data t live
  exact ⟨A,fin,Offsets,d⟩

#print axioms guardStrings
#print axioms guardRate_nonneg
#print axioms guardedStep
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
