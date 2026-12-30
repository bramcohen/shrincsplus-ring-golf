import Alias29PinChain
import Alias29ContactsPairCutMean
import Alias29ContactsPairCutRoot
import Alias29PartialTail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paths Paired
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
variable {X : Type} {p : X → Path} {S T : Finset X} {M : ℚ} {b t u : ℕ}
    {key : X → Fin u} {w : Path} {g : Status}
def schedule (u b : ℕ) (g : Status) : List Pin → ℚ
  | [] => 1
  | e::l => by
    classical
    exact if ready b e.1 g then startPin u b e.1 g * factor e.1 l else schedule u b g l
theorem scheduled (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w S b M g) (sub : T ⊆ S)
    (l : List Pin) (hl : valid t l) (h : ∀ x ∈ T, visits (p x) l) :
    (T.card:ℚ) ≤ M*schedule u b g l := by
  classical
  induction l generalizing t with
  | nil =>
    rw [schedule,mul_one]
    exact (Nat.cast_le.mpr (card_le_card sub)).trans (Paired.totalHistory hu hw old)
  | cons e l ih =>
    rw [valid] at hl
    have h' := fun x hx a ha => h x hx a (List.mem_cons_of_mem e ha)
    rw [schedule]
    split
    · rename_i r
      have v (x : X) (hx : x ∈ T) := h x hx e List.mem_cons_self
      rw [← mul_assoc]
      exact chain (initialPin hw old sub r hl.2.1 v) v l hl.2.2 h'
    · exact ih hl.2.2 h'
#print axioms scheduled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
