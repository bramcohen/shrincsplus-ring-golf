import Uniform2752InteriorJointRoleExclusions
import Uniform2752InteriorJointLatestRank
import Uniform2752InteriorJointExitInterval
import Uniform2752InteriorHistoryLocal
import Uniform2752InteriorParamPrefix

/-! JointExitBudget2752. Chronological last-record identity (`movedLatest` →
`D.Linked`) and short-edge exit allowance (`Fresh.allowance` → `D.Seeded`). -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Histories
open Finset Labels Labels.Replay BandOrder Uniform2752InteriorBandRates
open Sieve.Large.Direct.Frame
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {ι ρ Ω Λ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ] [Fintype Λ]
    {M : Model ι ρ} {I : Finset ρ} {b : ι → ℚ} (D : M.Histories I Ω Λ)

/-- When intra-block crossings between moved and unmoved records are `Framed`,
the ordinal `latest` agrees with the chronological `latest` on every live extension. -/
theorem movedLatestOn {c : ρ → Conf ι} (z : D.Ext c)
    (tape : Tape Λ) (a : ι → Record Λ) (j N : ℕ) (tie : ι → ℕ)
    (bound : ∀ x ∈ M.U I c, tie x < N)
    (inj : Set.InjOn (fun x => ordinal j N (a x) (tie x)) ↑(M.U I c))
    (labEq : ∀ x, (a x).label = D.labs c z x)
    (ties : ∀ x ∈ M.U I c, ∀ w ∈ M.U I c,
      (a x).date = (a w).date → (a x).label = (a w).label → x = w)
    (frame : ∀ x ∈ M.U I c, ∀ w ∈ M.U I c, (a x).date < (a w).date →
      (a x).date / 4 = (a w).date / 4 → shifted j (a x) = true → shifted j (a w) = false →
        Framed tape (a x) (a w))
    {y : ι} (hy : y ∈ M.U I c) :
    latest (M.U I c) (fun x => (a x).date) y (D.labs c z) (D.labs c z y) =
      latest (M.U I c) (fun x => ordinal j N (a x) (tie x)) y (D.labs c z) (D.labs c z y) := by
  have hfun : (fun x => (a x).label) = D.labs c z := funext labEq
  have h := movedLatest tape a j N tie hy bound inj ties frame (D.labs c z)
    (fun _ _ _ => (labEq _).symm)
  rwa [hfun, labEq y] at h

/-- Lift chronological `latest` head-tail alignment to `D.Linked` via `linked_of_last`. -/
theorem movedLinked {c : ρ → Conf ι} (rank : ι → ℕ) (z₀ : D.Ext c)
    (headLast : ∀ z : D.Ext c, ∀ y ∈ (D.src z.val.1).heads,
      latest (M.U I c) rank y (D.labs c z) (D.labs c z y) =
        some ((D.src z.val.1).tail y)) :
    D.Linked c rank :=
  D.linked_of_last z₀ fun z y hy =>
    let h := latest_spec (headLast z y hy)
    ⟨h.2.1, h.2.2.1⟩

/-- Prefix-level short-edge exit allowance bound: `Fresh.allowance` applied to
`main l (latest ...)` and `separate l (latest ...)`. -/
theorem shortEdgeAllowance {c : ρ → Conf ι} {rank : ι → ℕ} {y : ι} {f : ι → Λ}
    (inp : Inputs) (k : Fin 3) (width : inp.u = 16 ↔ k = 0)
    (E : Fin 9 → Finset Λ)
    (limit : Reentry.InteriorFold.Bands.adjusted k (fun blk => (E blk).card) ≤ inp.e)
    (s z : ℕ) (g triple : Bool) (hs : s ≤ 45) (guard : g = true → s = 44)
    (main separate : Λ → Option ι → Fresh.Exit)
    (record : ∀ l x t, main l (latest (M.U I c) rank y f l) = some (x, t) →
      ∀ blk : Fin 9, t / 4 = blk.val → l ∈ E blk)
    (sep : ∀ l x t, main l (latest (M.U I c) rank y f l) = some (x, t) →
      reaches x (s - (t + 1)) z → (if g then 9 else 10) ≤ s - (t + 1))
    (hj : inp.j ≤ 27) (l₀ : Λ)
    (only : ∀ l, l ≠ l₀ → separate l (latest (M.U I c) rank y f l) = none)
    (near : ∀ x t, separate l₀ (latest (M.U I c) rank y f l₀) = some (x, t) →
      ∃ i, i ≤ 5 ∧ (triple = true → i ≤ 1) ∧ t = inp.j + i + 1 ∧
        (reaches x (s - (inp.j + i + 2)) z → (if g then 9 else 10) ≤ s - (inp.j + i + 2))) :
    ∑ l, (Fresh.surcharge s z (main l (latest (M.U I c) rank y f l)) +
      Fresh.surcharge s z (separate l (latest (M.U I c) rank y f l))) ≤
      (extra inp s g : ℚ) + exitUnit triple (s - inp.j) :=
  Fresh.allowance inp k width E limit s z g triple hs guard
    (fun l => main l (latest (M.U I c) rank y f l))
    (fun l => separate l (latest (M.U I c) rank y f l))
    record sep hj l₀ only near

/-- Assemble a `D.Seeded` local budget from a 5-role `RoleExclusion` (`M1`)
and a short-edge exit allowance bound (`shortEdgeAllowance`). -/
def seededOfRole {c : ρ → Conf ι} {rank : ι → ℕ} {y : ι} {f : ι → Λ}
    {u s owner point d : ℕ} {A : ℚ}
    (excl : RoleExclusion (M.U I c) rank (D.labs c) y f d)
    (width : 2 ≤ u) (count : 0 < Fintype.card Λ)
    (live : 1024 < u * 2 ^ s) (hw : owner < u) (hz : point < 2049)
    (bill : b y = max (value (Uniform2752InteriorBandRates.basic u (Fintype.card Λ) s) - d) 0 + A)
    (main separate : Λ → Option ι → Fresh.Exit)
    (allow : ∑ l, (Fresh.surcharge s point (main l (latest (M.U I c) rank y f l)) +
      Fresh.surcharge s point (separate l (latest (M.U I c) rank y f l))) ≤ A)
    (priced : ∀ z : D.Ext c, agrees (M.U I c) rank y f (D.labs c z) →
      let l := D.labs c z y
      let r := latest (M.U I c) rank y (D.labs c z) l
      Fresh.Priced u owner s point (D.base z.val.1 y) (main l r) (separate l r)) :
    D.Seeded b c rank y f where
  u := u
  s := s
  owner := owner
  point := point
  d := d
  E := excl.E
  A := A
  main := main
  separate := separate
  width := width
  count := count
  live := live
  hw := hw
  hz := hz
  enough := excl.enough
  bill := bill
  allow := allow
  hit z pre := ⟨excl.avoid z pre, priced z pre⟩

#print axioms movedLatestOn
#print axioms movedLinked
#print axioms shortEdgeAllowance
#print axioms seededOfRole
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Histories
