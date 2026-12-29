import Uniform2754ChainThreeNamedRolling
import Uniform2754ChainRepairPhysicalAdaptive
import Uniform2754ChainRepairPhysicalBackward

/-!
New module (no old counterpart). The lane-A exclusion `Named.Excluded`
(`docs/reduction/ThreeGridNamedAccounts.md`, "A local lemma for the physical count": "Require
that A is excluded on this archive, using the physical witness as in Changes §4"; w8's ruling,
bramcohen/w8-accounts 5c5a96257b: "restore gives Lane.honest, A implies near at b"), reduced to
the absence of `near` for the named labels at the cut.

* `unguided`: the converse of `adaptive`. A guided archive row is `possible` for the adaptive
  choice `pick`.
* `Named.Quiet … e`: on every selected admitted archive of every trial event, no named label is
  `near` the goal at date `e`.
* `Named.excludedOf`: `Quiet` at the cut `s` gives `Excluded`. A selected archive is the
  truncation of a physical track (`Archive.selected`). Its initial lanes are `backward` of that
  track (`project`), which `restore` shows honest at `s`, and lane A at `s` forces `near` at `s`
  (`Lane.honest`).

`Quiet` is a hypothesis, discharged at the chain level from the role witness. That is the
remaining part of w8's argument: `absentVisit` with prefix block `b−4` for far and middle, and
the encoded sibling for near. It is jointly satisfiable with the others: with `Nm = ∅` it is
vacuous.
-/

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
set_option Elab.async false
variable {n B s : ℕ}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
open Coins.Density

variable {a : Fin n → Contacts.Path} {w : Contacts.Path} {q g r : ℕ} {bs : List ℕ}
    {us : Atlas (Fin n)} {R : Ranks (Fin n)} {M : Policies} {z : Lanes n} {X : Tracks n}

/-- The converse of `adaptive`. -/
theorem unguided {all : List ℕ} (ord : bs.Pairwise (· < ·))
    (ok : ∀ b∈bs,(all.filter fun i => decide (b < i))=(bs.filter fun i => decide (b < i)))
    (h : guided r q g a w R X z M bs us) :
    Wide.Repair.Hybrid.possible (pick r (Wide.Repair.missing a w R) X z M all)
      r q g a w R bs us := by
  induction bs generalizing us with
  | nil =>
    cases us with
    | nil => simp [Wide.Repair.Hybrid.possible]
    | cons => simp [guided] at h
  | cons b bs ih =>
    cases us with
    | nil => simp [guided] at h
    | cons x xs =>
      obtain ⟨k,e⟩ := List.pairwise_cons.mp ord
      rw [guided] at h
      rw [Wide.Repair.Hybrid.possible]
      refine ⟨?_,ih e ?_ h.2⟩
      · have same : (all.filter fun i => decide (b < i))=bs := by
          rw [ok b List.mem_cons_self]
          simp only [List.filter_cons,lt_self_iff_false,decide_false,Bool.false_eq_true,if_false]
          exact List.filter_eq_self.mpr (fun i hi => decide_eq_true (k i hi))
        unfold pick
        rw [same]
        exact h.1
      intro j hj
      rw [ok j (List.mem_cons_of_mem _ hj)]
      simp [not_lt.mpr (k j hj).le]

namespace Named

/-- No named label is `near` the goal at date `e`, on every selected admitted archive of every
trial event (the quantifiers of `Excluded`). -/
def Quiet (s B q f : ℕ) (bs : List ℕ) (g : ℕ) (M : Policies) (H : Fin n → Bool)
    (S : Tape → Fin n → Finset Seed) (C : Tape → Fin n → Account) (Nm : Finset (Fin n))
    (e : ℕ) : Prop :=
  ∀ (T K : Finset (Fin n)) (v : DrawRanks n) (t : Tape) (j : Trial T) (u : Archive n),
    j.2.2∈Fintype.piFinset (S t) → requests s B q f bs T K H v t j.1 j.2.1 j.2.2 →
    u.selected bs g q f M (terminalLane T K) (symbols v) (play ∘ shifts j.2.1 j.2.2)
      (goal B (Coins.shift j.2.1 t)) →
    u.admits B t s g (C t) bs T K j.2.2 →
    ∀ i∈Nm,¬ near (play (shifts j.2.1 j.2.2 i)) (goal B (Coins.shift j.2.1 t)) e

/-- Quiet named labels at the cut never open in lane A. -/
theorem excludedOf {f : ℕ} {H : Fin n → Bool} {S : Tape → Fin n → Finset Seed}
    {C : Tape → Fin n → Account} {Nm : Finset (Fin n)}
    (dates : calendar s bs) (quiet : Quiet s B q f bs g M H S C Nm s) :
    Excluded s B q f bs g M H S C Nm := by
  intro T K v t j u hx req sel adm i hi ha
  obtain ⟨X,phys,gd,_,hu⟩ := id sel
  obtain ⟨_,_,key,_⟩ := id req
  have endOK (i) : (terminalLane T K i).honest (play (shifts j.2.1 j.2.2 i))
      (goal B (Coins.shift j.2.1 t)) 36 := by
    unfold Lane.honest
    rw [←key]
    unfold terminalLane
    by_cases l : i∈K <;> by_cases m : i∈T <;> simp [l,m]
  have pos := unguided (all:=bs) (ascending dates).1 (fun _ _ => rfl) gd
  obtain ⟨_,hon⟩ := restore dates pos phys endOK
  let m := Wide.Repair.missing (play ∘ shifts j.2.1 j.2.2) (goal B (Coins.shift j.2.1 t)) (symbols v)
  have eu : u.initial g bs T K = (truncate X m bs u.rows).initial g bs T K :=
    congrArg (fun y : Archive n => y.initial g bs T K) hu
  have eb := (project (g:=g) (m:=(truncate X m bs u.rows).masks) (m':=m)
    (X:=(truncate X m bs u.rows).tracks) (Y:=X) (bs:=bs) u.rows (terminalLane T K)
    (fun d hd => by simp [truncate,hd])).2.1
  have ha' : backward g m X (terminalLane T K) bs u.rows i = .a := by
    rw [←eb]
    have := congrFun eu i
    rw [ha] at this
    exact this.symm
  exact quiet T K v t j u hx req sel adm i hi ((hon i).2 ha')

end Named
end Coins.Account

open Coins.Account in
#print axioms unguided
open Coins.Account in
#print axioms Named.excludedOf
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
