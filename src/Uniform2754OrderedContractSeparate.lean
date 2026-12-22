import Uniform2754OrderedContractRun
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
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

variable {G d : ℕ}

open Reentry.Uniform2754.HighSource.Rolling

open Colors CarrierPaid CarrierRolled CarrierAccept

namespace CensusSum

attribute [local instance] laneFinite
namespace Contract

def skipAt (r : Fin n → Op) (i a : Fin n) : Op := if a=i then 1 else r a

theorem peelOne (r : Fin n → Op) (hr : ∀ a b, Commute (r a) (r b)) (i : Fin n) :
    compose n r = compose n (skipAt r i) * r i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [compose,skipAt]
    | succ i =>
      simp only [compose]
      have eq : (fun a : Fin n => skipAt r i.succ a.succ) =
          skipAt (fun a => r a.succ) i := by
        funext a
        simp [skipAt]
      rw [eq,ih (fun a => r a.succ) (fun a b => hr _ _) i]
      rw [show skipAt r i.succ 0 = r 0 from if_neg (Ne.symm (Fin.succ_ne_zero i))]
      rw [mul_assoc,mul_assoc,(hr i.succ 0).eq]

def outside {m : ℕ} (f : Fin m ↪ Fin n) (r : Fin n → Op) (a : Fin n) :=
  if a ∈ univ.image f then 1 else r a

/-- Move all marked slots to the right, in the order of the embedding. -/
theorem peelMany {m : ℕ} (f : Fin m ↪ Fin n) (r : Fin n → Op)
    (hr : ∀ a b, Commute (r a) (r b)) :
    compose n r = compose n (outside f r) * compose m (fun i => r (f i)) := by
  induction m generalizing r with
  | zero =>
    have e : outside f r = r := by funext a; simp [outside]
    rw [e,compose,mul_one]
  | succ m ih =>
    let t : Fin m ↪ Fin n := ⟨fun i => f i.succ,fun _ _ h => Fin.succ_injective _ (f.injective h)⟩
    have comm : ∀ a b, Commute (skipAt r (f 0) a) (skipAt r (f 0) b) := by
      intro a b
      unfold skipAt
      split_ifs <;> first | exact hr a b | simp [Commute,SemiconjBy]
    have off : outside t (skipAt r (f 0)) = outside f r := by
      funext a
      have mem : a ∈ univ.image f ↔ a=f 0 ∨ a ∈ univ.image t := by
        simp only [mem_image,mem_univ,true_and]
        rw [Fin.exists_fin_succ]
        rw [show f 0 = a ↔ a = f 0 from eq_comm]
        rfl
      unfold outside skipAt
      split_ifs <;> first | rfl | tauto
    have on : (fun i => skipAt r (f 0) (t i)) = fun i : Fin m => r (f i.succ) := by
      funext i
      change skipAt r (f 0) (f i.succ) = _
      exact if_neg (fun e => Fin.succ_ne_zero i (f.injective e))
    rw [peelOne r hr (f 0),ih t _ comm,off,on,mul_assoc]
    rfl

variable {shape : List Tile} (f : Fin shape.length ↪ Fin n) (last : Fin shape.length)
    (st : Fin n → Status) (j lag g : ℕ)

def pins (i : Fin shape.length) :=
  if i=last then marked j (j+1+lag) g 10 else
    marked j (j+1+lag) (shape.get i).1 (if (shape.get i).2=0 then 9 else 10)

def helper (j lag : ℕ) (z : Status) := step (row (statusChoice j lag z))

theorem pins_eq :
    (fun i => entry f last st j lag g (f i)) = pins last j lag g := by
  funext i
  simp [entry,pins,roleImage]

theorem off_eq :
    outside f (entry f last st j lag g) = outside f (fun a => helper j lag (st a)) := by
  funext a
  unfold outside
  split
  · rfl
  rename_i h
  have ne : a ≠ f last := fun e => h (mem_image.mpr ⟨last,mem_univ _,e.symm⟩)
  have no : ¬ ∃ i,f i=a := by simpa using h
  simp [entry,ne,role,no,helper]

/-- The tile operator is independent of the status assignment and its embedding. -/
theorem separate (T : Table) :
    run n (combined (assigned f st j lag) (f last) j (j+1+lag) g) T =
      compose n (outside f (fun a => helper j lag (st a)))
        (compose shape.length (pins last j lag g) T) ⟨0,0,0,0,0⟩ := by
  have h (a b : Fin n) : Commute (entry f last st j lag g a) (entry f last st j lag g b) := by
    rw [← entry_eq,← entry_eq]
    exact steps_commute _ _
  rw [assigned_run,peelMany f _ h,pins_eq,off_eq,Module.End.mul_apply]

#print axioms separate
end Contract
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
