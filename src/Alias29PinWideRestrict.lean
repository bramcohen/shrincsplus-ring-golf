import Alias29PinWideActual
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



def billable (g : H → Status) (u : ℕ) (o : H → Option Ticket) (T : ℕ → ℕ → ℚ) :=
  amount (fun j => ticketQuote (g j) u (o j)) (fun j => nameAfter (g j) (o j)) T
def reserve (p : X → Path) (V : H → Finset X) (w : Path) (o : H → Option Ticket) :=
  fun j => (V j).filter fun x => ∀ t,o j=some t → t.keeps 32 (p x) w
theorem reserveMem {V : H → Finset X} {o : H → Option Ticket} {x : H → X}
    (hx : x ∈ Fintype.piFinset V) (hit : meets (p ∘ x) w 32 o) :
    x ∈ Fintype.piFinset (reserve p V w o) :=
  Fintype.mem_piFinset.mpr fun j => mem_filter.mpr
    ⟨Fintype.mem_piFinset.mp hx j,fun t h => (hit j t h).2⟩
variable {u : ℕ} {key : X → Fin u} {M N : H → ℚ} {V : H → Finset X}
  {r : H → Choice} {m : H → Bool}
theorem reservedCost (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (S j) 8 (M j) (g j))
    (sub : ∀ j,V j ⊆ S j) (ne : ∀ j,(V j).Nonempty)
    (model : ∀ j,∀ x ∈ V j,Choice.Matches (p x) w 32 (r j))
    (next : ∀ j,Paired.History p key w (V j) 9 (N j) ((g j).after 8 (r j) (m j)))
    (o : H → Option Ticket) (dark : ∀ j t,o j=some t → (r j).shape=.dark)
    (T : ℕ → ℕ → ℚ) (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h) :
    (∑ a ∈ Fintype.piFinset (reserve p V w o),avg (finalMean w (p ∘ a))) ≤
      (∏ j,N j)*billable (fun j => (g j).after 8 (r j) (m j)) u o T := by
  rw [billable,←amountScale]
  refine mixedCost hu hw (key:=key) ?_ T cap
  intro j
  exact enroll hu hw (old j) (sub j) (ne j) (filter_subset _ _) (model j) (next j)
    (o j) (dark j) (fun t ht _ hx => (mem_filter.mp hx).2 t ht)
#print axioms reservedCost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
