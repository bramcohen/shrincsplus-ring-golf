import Uniform2754CallsRows
import Uniform2754CallsAddress
import Uniform2754Menu
import Alias29Scan

/-! Sample a complete private site from a genuine pair and unary table.
Table rows are indexed by output degree, with the pair answer at degree 7.
A repeated unary input switches to a fallback injection for the auxiliary
experiment. Agreement only needs the seven intermediate lists to be clean. -/
namespace Uniform2754.Calls.Wire
open Alias29.Shortage (Ans Node merkleNodeOf toNat_merkle)
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 180000

def packLabel (a : Menu.Label) : Label := ⟨a.1.val + a.2.val * 2^121, by omega⟩

theorem pack_inj : Function.Injective packLabel := by
  intro a b e
  have h := congrArg Fin.val e
  simp only [packLabel] at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def labelOf (v : Ans) := packLabel (Menu.label v.toFin)

/-- Project away one low bit of information when testing for collisions.
Equality of the actual labels implies equality in the shortage model. -/
theorem coarsen {v w : Ans} (eq : labelOf v = labelOf w) :
    merkleNodeOf v = merkleNodeOf w := by
  have h := pack_inj eq
  have lo := congrArg (fun z : Menu.Label => z.1.val) h
  have hi := congrArg (fun z : Menu.Label => z.2.val) h
  change v.toNat % 2^121 = w.toNat % 2^121 at lo
  change v.toNat / 2^128 % 2^64 % 131 = w.toNat / 2^128 % 2^64 % 131 at hi
  have h120 := congrArg (· % 2^120) lo
  simp only [Nat.mod_mod_of_dvd _ (show 2^120 ∣ (2:ℕ)^121 by decide)] at h120
  apply BitVec.eq_of_toNat_eq
  rw [toNat_merkle,toNat_merkle,h120,Alias29.Shortage.HI_A,hi]

variable {m : ℕ} (hm : m ≤ 2^129)

def route (hm : m ≤ 2^129) (a : Fin m → Ans) : Fin m → Label :=
  if Function.Injective (labelOf ∘ a) then labelOf ∘ a else Fin.castLE hm

theorem route_inj (a : Fin m → Ans) : Function.Injective (route hm a) := by
  unfold route
  split
  · assumption
  · exact Fin.castLE_injective hm

theorem direct (a : Fin m → Ans) (h : Function.Injective (merkleNodeOf ∘ a)) :
    route hm a = labelOf ∘ a := by
  have h1 : Function.Injective (labelOf ∘ a) := fun _ _ e => h (coarsen e)
  rw [route,if_pos h1]

abbrev Column (m n : ℕ) := Fin (n+1) → Fin m → Ans
abbrev Unary (n : ℕ) := Fin n → Label → Ans
abbrev Source (m n : ℕ) := Unary n × (Fin m → Ans)

abbrev sample (hm : m ≤ 2^129) := Rows.draw (route hm)

theorem lookup (n : ℕ) (p : Source m n) (i : Fin n) :
    sample hm n p i.castSucc =
    p.1 i ∘ route hm (sample hm n p i.succ) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [sample,Rows.draw,Function.comp_def]
    | succ i =>
      simpa [sample,Rows.draw,Fin.tail] using ih (Fin.tail p.1,p.2) i

theorem bottom (n : ℕ) (p : Source m n) :
    sample hm n p (Fin.last n) = p.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sample
    rw [show Fin.last (n+1) = (Fin.last n).succ by rfl,Rows.draw,Fin.cons_succ]
    exact ih _

theorem follows (n : ℕ) (p : Source m n)
    (ok : ∀ i : Fin n, Function.Injective (merkleNodeOf ∘ sample hm n p i.succ))
    (i : Fin n) (k : Fin m) :
    sample hm n p i.castSucc k = p.1 i (labelOf (sample hm n p i.succ k)) := by
  rw [lookup,direct hm _ (ok i)]
  rfl

#print axioms coarsen
#print axioms follows
end
end Uniform2754.Calls.Wire
