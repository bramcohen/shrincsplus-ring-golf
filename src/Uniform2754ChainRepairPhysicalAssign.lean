import Uniform2754ChainRepairPhysicalChoicesBound
import Uniform2754ChainRepairPhysicalCardinality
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
variable {I : Type} [Fintype I] [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

def mult (last : Bool) (P : Census) (d m j r k : ℕ) :=
  d.choose (j+(r+k)-m) * ((j+(r+k)).choose j * ((r+k).choose r *
    ((P.a+(if last then P.b-j else 0)).choose P.a *
     (P.c-r+(P.d-k)).choose (P.c-r))))

structure Match (o : I → Operation) (a : I → Lane) (last : Bool)
    (P : Census) (M : Finset I) (j r k : ℕ) (p : I → Lane) : Prop where
  fits : usable o a last p
  size : census p=P
  picked : markers o p=M
  b : taken o p .b=j
  c : taken o p .c=r
  d : taken o p .d=k

theorem leB (o : I → Operation) (p : I → Lane) :
    taken o p .b ≤ (census p).b := by
  have h := splitCard o p .b;rw [findCard] at h
  exact (Nat.le_add_left _ _).trans (le_of_eq h)
theorem leC (o : I → Operation) (p : I → Lane) :
    taken o p .c ≤ (census p).c := by
  have h := splitCard o p .c;rw [findCard] at h
  exact (Nat.le_add_left _ _).trans (le_of_eq h)
theorem leD (o : I → Operation) (p : I → Lane) :
    taken o p .d ≤ (census p).d := by
  have h := splitCard o p .d;rw [findCard] at h
  exact (Nat.le_add_left _ _).trans (le_of_eq h)

variable {P : Census} {M : Finset I} {j r k : ℕ}

theorem matching {J : Type} {f : J → I → Lane} {U : Finset J}
    (uniq : Set.InjOn f (U : Set J))
    (all : ∀ i∈U,Match o a last P M j r k (f i)) :
    U.card ≤ mult last P (exits o).card M.card j r k := by
  rcases U.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  let V := palette (exits o) M (idleSlots o a .b) (idleSlots o a .d)
    (j+(r+k)-M.card) j r P.a (P.c-r)
  have sub (i) (hi : i∈U) : key o (f i)∈V := by
    obtain ⟨u,rfl,rfl,rfl,rfl,rfl⟩ := all i hi
    exact choices u
  have inj : Set.InjOn (fun i => key o (f i)) (U : Set J) := by
    intro i hi l hl eq
    have w := all i hi
    have b := all l hl
    exact uniq hi hl (recover w.fits b.fits (w.picked.trans b.picked.symm) eq)
  have b := all x hx
  refine (card_le_card_of_injOn _ sub inj).trans ?_
  refine le_trans (paletteSize _ _ _ _ _ _ _ _ _) (le_of_eq ?_)
  have small : M.card ≤ j+(r+k) := by
    rw [←b.picked,←b.b,←b.c,←b.d]
    have l := card_le_card (show markers o (f x)⊆links o (f x) from filter_subset _ _)
    rw [linksCard] at l
    omega
  rw [countB b.fits,countD b.fits,b.size,b.b,b.c,b.d,Nat.add_sub_of_le small]
  simp only [mult,Nat.add_sub_cancel_left]

#print axioms matching
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

