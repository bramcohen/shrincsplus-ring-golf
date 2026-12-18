import Uniform2754ChainRimRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}

open Wide.History2754.Witness.Repeated

def lateUnit (l : Wide.Ticket) (flag : Bool) :=
  Repeated.fee (32+l.d.val) l.j (options 8 l.j l.n) 1 flag

theorem pass (i j : ℕ) (O : Finset ℤ) (a : ℚ) (l : Wide.Ticket) (flag : Bool) :
    Repeated.chain i j O a (some l) flag =
      Repeated.chain i j O a none true * lateUnit l flag := by
  rw [Repeated.chain,Repeated.chain,lateUnit,←scaleFee,mul_one]

theorem posted (d : Fin 4) (u : ℕ) (S : Status) (far : Bool) (credit : ℕ)
    (l : Wide.Ticket) (flag : Bool) :
    scoreRate u S d far credit (some l) flag =
      scoreRate u S d far credit none true * lateUnit l flag := by
  simp only [scoreRate,pass,sum_mul]

variable (d : Fin 4) (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
    (A B : Chart) (y : Named D A.D B.D r b) (u : ℕ) (g : H → Status) (j : H)

theorem reused (a : Option Wide.Ticket) (has : j ∈ firstOwners r b y ∨ a ≠ none)
    (l : Wide.Ticket) (flag : Bool) :
    point d root score A B y u g j a (some l) flag =
      point d root score A B y u g j a none true * lateUnit l flag := by
  by_cases t : j ∈ firstOwners r b y
  · simp only [point,if_pos t,Pool.offerAt,one_mul,rootRate,pass,posted]
    split <;> ring
  cases a with
  | none => exact ((has.resolve_left t) rfl).elim
  | some e =>
    simp only [point,if_neg t,pairRate,pass]

theorem firstOne (t : j ∈ firstOwners r b y) :
    BatchData.multiplier u g r b j = 1 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp t
  have h : (Assignment.front r b y).1 i ∈ Assignment.common r b := (y.1 (.inl i)).property
  obtain ⟨hr,hb⟩ := (mem_filter.mp h).2
  simp only [BatchData.multiplier,hr,hb,Wide.fee,Paired.cost,Choice.shape,if_true,one_mul]

theorem reusePrice (i : B.D)
    (late : j = back r b y i)
    (ok : (Fintype.piFinset B.menu).Nonempty)
    (early : ∀ a ∈ visits A (Assignment.front r b y).2 j,j ∈ firstOwners r b y ∨ a ≠ none)
    (flag : Bool) :
    unitFee d root score A B y u g j flag =
      (∑ a ∈ visits A (Assignment.front r b y).2 j,
        point d root score A B y u g j a none true) *
        (∑ l ∈ B.menu i,lateUnit l flag) := by
  subst j
  rw [factor,visitsOwn _ _ _ ok,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_image (fun _ _ _ _ e => Option.some.inj e),mul_sum]
  exact sum_congr rfl fun l _ => reused d root score A B y u g _ a (early a ha) l flag

#print axioms reusePrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
