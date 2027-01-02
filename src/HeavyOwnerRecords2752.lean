import HeavyOwnerScale2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace Target.Owners
open GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (k : Fin 3)

open Donor
open _root_.Uniform2752.Heavy.Middle.Contact (Plan bits)

variable (x : Core k) (S : Finset (Fin q)) {M X I : Type} [Fintype X] [DecidableEq X]
  {E : X → X → Prop} {b : X → ℚ} {e : X → X → ℚ} {R A : Finset X}
  (r : RecordProcess M (Fin q) X E b e R A) (p : Plan) (L : ℕ)

def events := fun j => (r.v j).contact

theorem records (terms : Finset I) (names : I → Fin r.n → Fin q)
    (tapes : I → Fin q → Tape k) (w : I → ℚ)
    (W : (Fin r.n → Fin q) → Fin q → Finset (Tape k))
    (hit : ∀ i ∈ terms, ∀ l, tapes i l ∈ W (names i) l)
    (grouped : ∀ f a, (∑ i ∈ terms with names i = f ∧ tapes i = a, w i) ≤
      ∏ l, μ k S l (a l))
    (m : (Fin r.n → Fin q) → Fin q → ℕ)
    (tested : (Fin r.n → Fin q) → Fin q → Bool)
    (size : ∀ f ∈ terms.image names, L + ∑ z, (p z).extra ≤ ∑ i, m f i)
    (sub : ∀ f ∈ terms.image names, ∀ i, W f i ⊆ supportSet k x S i)
    (cost : ∀ f ∈ terms.image names, ∀ i,
      Schedule k S i (tested f i) (W f i) (charges (events r) r.s f i) (m f i)) :
    ∑ i ∈ terms, w i ≤ r.total * (bits p / 2^L) := by
  have eq : r.total = assignments (List.ofFn (events r)) r.s := by
    simp only [RecordProcess.total,List.map_ofFn,events,Function.comp_def]
  rw [eq]
  refine named_records (events r) r.s terms names tapes w W (μ k S) (fun _ => path k)
    (fun _ _ => by unfold μ; positivity) hit grouped _ ?_
    (fun f i => (1/2:ℚ)^(m f i)) (fun f i => tapeHorizon (tested f i))
    (fun f hf => scale (m f) p L (size f hf)) ?_
  · exact div_nonneg (prod_nonneg fun _ _ => by positivity) (by positivity)
  exact fun f hf i => paid k x S (events r) r.s f i _ _ _ (sub f hf i) (cost f hf i)

end Target.Owners

#print axioms Target.Owners.records
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
