import Uniform2754ChainRepairPhysicalSupply
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account.Colors
open Rolling
variable {I : Type} [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

open Wide.Repair.Hybrid
variable {g q f : ℕ} {M : Policies} {z : Lanes n} {b c : Bin n}
variable {x : Chart n} {U : Finset (Bin n)}

theorem censusEnd (i : Teams n) :
    census i.final = Rolling.terminal i.live.card (i.all.card-i.live.card) := by
  have sub : i.live⊆i.all := i.property
  have act : find i.final .centered=i.live := by
    ext j; simp only [find,mem_filter,mem_univ,true_and]; by_cases l : j∈i.live <;> by_cases h : j∈i.all <;>
      simp [Teams.final,terminalLane,l,h]
  have mark : find i.final .b=i.all\i.live := by
    ext j; simp only [find,mem_filter,mem_univ,true_and]; by_cases l : j∈i.live <;> by_cases h : j∈i.all <;>
      simp [Teams.final,terminalLane,l,h]
  have empty (y : Lane) (ne : y≠.centered) (no : y≠.b) (nz : y≠.none) : find i.final y=∅ := by
    ext j; simp only [find,mem_filter,mem_univ,true_and]; by_cases l : j∈i.live <;> by_cases h : j∈i.all <;>
      simp [Teams.final,terminalLane,l,h,Ne.symm ne,Ne.symm no,Ne.symm nz]
  rw [census,←findCard,←findCard,←findCard,←findCard,←findCard,
    act,mark,card_sdiff_of_subset sub,empty .a (by decide) (by decide) (by decide),
    empty .c (by decide) (by decide) (by decide),empty .d (by decide) (by decide) (by decide)]
  rfl

theorem terminalScale (k h : ℕ) : scale (Rolling.terminal k h)=h.factorial := by
  simp [scale,Rolling.terminal]

theorem finalPrice (i : Teams n) (E : ℕ → ℕ → ℚ) (T : ℕ → Table)
    (pay : ∀ k h,k+h≤n → E k h ≤ (h.factorial:ℚ)*T 36 (Rolling.terminal k h)) :
    i.cost E ≤ rescale T 36 i.final := by
  have le : i.live.card ≤ i.all.card := card_le_card i.property
  have small : i.all.card≤n := by simpa using card_le_univ i.all
  rw [rescale,censusEnd,terminalScale]
  exact pay _ _ (by omega)
#print axioms finalPrice
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

