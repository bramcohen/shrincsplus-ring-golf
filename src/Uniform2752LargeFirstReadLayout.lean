import Uniform2752LargeFirstReadClosed
import Uniform2752LargeFirstReadDraws

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)

variable [Fintype P] [Fintype N] [DecidableEq P] [DecidableEq N] [Subsingleton N]
    {n : ℕ} (e : Fin n ≃ Visits t c P N) (m : ℕ)
    (M A : Finset P) (guard : P → Bool)

/-- M is the first-marker group. A contains the points still available
to serve as matching sources after their own observation. -/
structure Layout : Prop where
  stop : ∀ z, b.centerStop D (.inl z)
  endAt : ∀ z, guard z = true → (b.point z).start = 44
  frame : ∀ z, target (Event.path k r) (b.point z) (guard z)
  first : ∀ i ∈ D, Set.InjOn (fun z => b.obs z i) ↑M
  closed : ∀ z ∉ A, ∀ i ∈ D, b.closed z i

def reserved (z : P) : Finset (Visits t c P N) :=
  if z ∈ M then beforeSet (number e) (M.image Sum.inl) (.inl z) else ∅

def rateAt (a : Visits t c P N) : ℚ :=
  if (b.loc a).continued then 1 / 2^((b.loc a).finish-(b.loc a).start)
  else max 0 (match a with
    | .inl z => b.priceAt m a (guard z) (reserved e M z).card
    | .inr (.inl (.inr (.inl u))) => b.priceAt m a false (excluded e u)
    | _ => 0)

theorem rate_nn (a : Visits t c P N) : 0 ≤ b.rateAt e m M guard a := by
  unfold rateAt
  split
  · positivity
  exact le_max_left _ _

theorem reserve_ok (layout : b.Layout D M A guard) (z : P) :
    Deduction b.pick e D (.inl z) (reserved e M z) := by
  unfold reserved
  split
  next yes =>
    apply group_rank _ _ _ _ _ (mem_image_of_mem _ yes)
    intro i hi a ha u hu eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    rw [layout.first i hi hx hy eq]
  exact deduction_none _ _ _ _

theorem extra_frame (a : Extras t c) :
    target (Event.path k r) (p.extraPoint k t r c x a) false := by
  let s := (p.extraPoint k t r c x a).start
  change Donor.normalTarget (Event.path k r) s (Rank.arrivalSite (Event.path k r) s)
  refine ⟨s,0,⟨((Event.path k r).dir s).toNat,?_,?_⟩,rfl,by decide⟩
  · cases (Event.path k r).dir s <;> decide
  simp [Rank.arrivalSite]

#print axioms reserve_ok
#print axioms extra_frame
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
