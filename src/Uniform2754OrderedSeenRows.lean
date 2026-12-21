import Uniform2754OrderedOfferFirst
import Uniform2754ChainRepairPhysicalDraw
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

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}


namespace Offers

variable {i : Fin n} {D : Finset Seed} {C : Account} {P : ℚ}
    {y : List (Record (Fin n))}


variable {a a' w' : Contacts.Path} {Y : ℕ → Run}

/-- Keep the physical run and every ticket, so that the account can be chosen after the first use. -/
def seenRows (a w : Contacts.Path) (g : ℕ) (i : Fin n) (m : Masks) (Y : ℕ → Run) :
    List ℕ → Atlas (Fin n) → Prop
  | [],[] => True
  | b::bs,y::ys => Models a w b (Y b) ∧
      (∀ u ∈ readRow g b i (m b) y, u.block=b ∧ u.holds a w) ∧
      seenRows a w g i m Y bs ys
  | _,_ => False

theorem seenRows.compileAt (dates : calendar s bs) (rows : seenRows a w g i m Y bs us)
    (start : C.hot=live a w s) :
    let acts := script g i m Y C bs us
    program s C acts ∧ reads a w s acts ∧ (process s C acts).hot=live a w 36 := by
  dsimp only
  induction bs generalizing s C us with
  | nil =>
    rw [calendar] at dates
    subst s
    cases us <;> simp [script,program,reads,process,start]
  | cons b bs ih =>
    cases us with
    | nil => simp [seenRows] at rows
    | cons u us =>
      obtain ⟨rfl,small,rest⟩ := dates
      rw [seenRows] at rows
      obtain ⟨ok,hit,next⟩ := chooseReal start rows.1 rows.2.1
      obtain ⟨d,e,f⟩ := ih rest rows.2.2 next
      rw [script]
      exact ⟨⟨small,ok,d⟩,⟨hit,e⟩,f⟩

theorem seenRows.enter (dates : calendar s bs) (entry : ready w s D C)
    (one : D.Nonempty) (rows : ∀ x∈D, seenRows (play x) w g i m (X i) bs us)
    (start : ∀ x∈D,C.hot=live (play x) w s)
    (last : ∀ x∈D,live (play x) w 36=true ↔ z i=.centered) :
    enters w D s g m X z i bs us C := by
  obtain ⟨x,hx⟩ := one
  have comp := (rows x hx).compileAt dates (start x hx)
  exact ⟨entry,comp.1,fun y hy => ((rows y hy).compileAt dates (start y hy)).2.1,
    (iff_of_eq (congrArg (·=true) comp.2.2)).trans (last x hx)⟩
#print axioms seenRows.enter
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
