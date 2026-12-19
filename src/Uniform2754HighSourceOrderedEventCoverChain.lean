import Uniform2754HighSourceOrderedEventCoverDedupe
import Uniform2754HighSourceOrderedCoverPrice
/-!
The chain over blocks, for families of roots (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

* `RootFam` : a finite family of root nodes (date `tt`, site `ss`); `RootFam.Rest k rho b` : every root is `Joined` to the leaves (date 46).
* `actFam rho T`, `futFam rho T` : the roots with date `<= T` and the others; `nextFam rho T c` : the frontier nodes (date `T`) of the covers `c` of the active roots, together with the future roots.
* `Lvl` : the level statement: for every family with dates in `[B m, 46]`, `BoxIH (Cls m) (Rest rho) (Ph m rho)`.
* `lvl_step` : `Lvl (m+1) -> Lvl m` from `cover_step_dedupe` with `T = B (m+1)` and the recursion inequality
  `sum over covers c of (prod over distinct cells (q r)) * Ph (m+1) (nextFam rho T c) <= Ph m rho`.
* `lvl_base` : the level at date 46 (all roots are `Visited` cells).
* `chain` : `Lvl 0` from the base and the steps.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

attribute [local instance] cellDecEq

structure RootFam where
  D : Type
  [fin : Fintype D]
  [dec : DecidableEq D]
  tt : D → ℕ
  ss : D → Site

attribute [instance] RootFam.fin RootFam.dec

def RootFam.Rest (k : Fin 3) {q : ℕ} (ρ : RootFam) (b : Bucket q) : Prop :=
  ∀ a : ρ.D, Joined (Event.tapes k b) (46 - ρ.tt a) (ρ.tt a) (ρ.ss a)

def actFam (ρ : RootFam) (T : ℕ) : RootFam where
  D := {a : ρ.D // ρ.tt a ≤ T}
  fin := inferInstance
  dec := Classical.decEq _
  tt a := ρ.tt a.1
  ss a := ρ.ss a.1

def futFam (ρ : RootFam) (T : ℕ) : RootFam where
  D := {a : ρ.D // ¬ ρ.tt a ≤ T}
  fin := inferInstance
  dec := Classical.decEq _
  tt a := ρ.tt a.1
  ss a := ρ.ss a.1

theorem rest_split (k : Fin 3) {q : ℕ} (ρ : RootFam) (T : ℕ) (b : Bucket q) :
    ρ.Rest k b ↔ (actFam ρ T).Rest k b ∧ (futFam ρ T).Rest k b := by
  constructor
  · intro h
    exact ⟨fun a => h a.1, fun a => h a.1⟩
  · rintro ⟨h1, h2⟩ a
    by_cases ha : ρ.tt a ≤ T
    · exact h1 ⟨a, ha⟩
    · exact h2 ⟨a, ha⟩

def nextFam (ρ : RootFam) (T : ℕ)
    (c : (a : (actFam ρ T).D) → BCover (T - (actFam ρ T).tt a)) : RootFam where
  D := (Σ a : (actFam ρ T).D, Fin (BCover.front (T - (actFam ρ T).tt a) (c a)
        ((actFam ρ T).tt a) ((actFam ρ T).ss a)).length) ⊕ (futFam ρ T).D
  fin := inferInstance
  dec := Classical.decEq _
  tt := Sum.elim (fun _ => T) (fun b => (futFam ρ T).tt b)
  ss := Sum.elim (fun p => (BCover.front (T - (actFam ρ T).tt p.1) (c p.1)
          ((actFam ρ T).tt p.1) ((actFam ρ T).ss p.1)).get p.2) (fun b => (futFam ρ T).ss b)

theorem rest_next (k : Fin 3) {q : ℕ} (ρ : RootFam) (T : ℕ)
    (c : (a : (actFam ρ T).D) → BCover (T - (actFam ρ T).tt a)) (b : Bucket q) :
    (nextFam ρ T c).Rest k b ↔
      ((∀ a : (actFam ρ T).D, ∀ u ∈ BCover.front (T - (actFam ρ T).tt a) (c a)
          ((actFam ρ T).tt a) ((actFam ρ T).ss a), Joined (Event.tapes k b) (46 - T) T u) ∧
        (futFam ρ T).Rest k b) := by
  unfold RootFam.Rest
  rw [show (∀ a : (nextFam ρ T c).D, Joined (Event.tapes k b) (46 - (nextFam ρ T c).tt a)
      ((nextFam ρ T c).tt a) ((nextFam ρ T c).ss a)) ↔
      (∀ p : (Σ a : (actFam ρ T).D, Fin (BCover.front (T - (actFam ρ T).tt a) (c a)
        ((actFam ρ T).tt a) ((actFam ρ T).ss a)).length),
        Joined (Event.tapes k b) (46 - T) T ((BCover.front (T - (actFam ρ T).tt p.1) (c p.1)
          ((actFam ρ T).tt p.1) ((actFam ρ T).ss p.1)).get p.2)) ∧
      (∀ a : (futFam ρ T).D, Joined (Event.tapes k b) (46 - (futFam ρ T).tt a)
        ((futFam ρ T).tt a) ((futFam ρ T).ss a)) from Sum.forall]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h a u hu
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hu
    exact h ⟨a, i⟩
  · intro h p
    exact h p.1 _ (List.get_mem _ p.2)

theorem boxIH_congr {q : ℕ} {Cls : (Fin q → Ticket → Prop) → Prop} {R R' : Bucket q → Prop}
    {V : (Fin q → Ticket → Prop) → ℚ} (h : BoxIH Cls R V) (e : ∀ b, R b ↔ R' b) :
    BoxIH Cls R' V := by
  intro H hH
  have := h H hH
  have e2 : probability (fun b => history H b ∧ R' b) = probability (fun b => history H b ∧ R b) :=
    prob_congr fun b => and_congr_right fun _ => (e b).symm
  rwa [e2]

theorem boxIH_mono {q : ℕ} {Cls : (Fin q → Ticket → Prop) → Prop} {R : Bucket q → Prop}
    {V V' : (Fin q → Ticket → Prop) → ℚ} (h : BoxIH Cls R V) (e : ∀ H, Cls H → V H ≤ V' H) :
    BoxIH Cls R V' := by
  intro H hH
  exact le_trans (h H hH) (mul_le_mul_of_nonneg_left (e H hH) (probNN _))

/-- The level statement. -/
def Lvl (k : Fin 3) {q : ℕ} (Cls : ℕ → (Fin q → Ticket → Prop) → Prop)
    (Ph : ℕ → RootFam → ℚ) (B : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ ρ : RootFam, (∀ a, B m ≤ ρ.tt a ∧ ρ.tt a ≤ 46) →
    BoxIH (Cls m) (ρ.Rest k) (fun _ => Ph m ρ)

theorem lvl_step (k : Fin 3) {q : ℕ} (Cls : ℕ → (Fin q → Ticket → Prop) → Prop)
    (Ph : ℕ → RootFam → ℚ) (B : ℕ → ℕ) (r : ℕ → ℚ) (m T : ℕ) (hT : B (m + 1) = T)
    (hB46 : T ≤ 46) (hPh0 : ∀ ρ, 0 ≤ Ph (m + 1) ρ)
    (hrec : ∀ ρ : RootFam, (∀ a, B m ≤ ρ.tt a ∧ ρ.tt a ≤ 46) →
      (∑ c : (a : (actFam ρ T).D) → BCover (T - (actFam ρ T).tt a),
        (∏ cell ∈ cellSet (fun a => BCover.cells (T - (actFam ρ T).tt a) (c a)
            ((actFam ρ T).tt a) ((actFam ρ T).ss a)),
          ((q : ℚ) * r cell.date)) * Ph (m + 1) (nextFam ρ T c)) ≤ Ph m ρ)
    (hcls : ∀ H, Cls m H → ∀ (S : Finset Contacts.Cell) (f : S → Fin q),
      Cls (m + 1) (fun i y => H i y ∧ ∀ κ : S, f κ = i → heldBy k y κ.1))
    (hleaf : ∀ H, Cls m H → ∀ (i : Fin q) (S : Finset Contacts.Cell),
      probability (fun y => H i y ∧ ∀ cell ∈ S, heldBy k y cell) ≤
        probability (H i) * ∏ cell ∈ S, r cell.date)
    (ih : Lvl k Cls Ph B (m + 1)) : Lvl k Cls Ph B m := by
  intro ρ hρ
  have hdates : ∀ a : (actFam ρ T).D, (actFam ρ T).tt a ≤ T := fun a => a.2
  have h1 := cover_step_dedupe k (Cls m) (Cls (m + 1)) (actFam ρ T).tt (actFam ρ T).ss T hdates hB46 r
    ((futFam ρ T).Rest k)
    (fun c => Ph (m + 1) (nextFam ρ T c)) (fun c => hPh0 _)
    (fun c => by
      refine boxIH_congr (ih (nextFam ρ T c) ?_) (rest_next k ρ T c)
      intro a
      rcases a with p | b
      · exact ⟨hT.le, hB46⟩
      · have h2 : ¬ ρ.tt b.1 ≤ T := b.2
        have h3 : (nextFam ρ T c).tt (Sum.inr b) = ρ.tt b.1 := rfl
        rw [h3]
        exact ⟨by omega, (hρ b.1).2⟩)
    hcls hleaf
  exact boxIH_mono (boxIH_congr h1 fun b => (rest_split k ρ T b).symm)
    (fun H hH => hrec ρ hρ)

theorem lvl_base (k : Fin 3) {q : ℕ} (Cls : ℕ → (Fin q → Ticket → Prop) → Prop)
    (Ph : ℕ → RootFam → ℚ) (B : ℕ → ℕ) (r : ℕ → ℚ) (M : ℕ) (hBM : B M = 46)
    (hPh : ∀ ρ : RootFam, (∀ a, ρ.tt a = 46) →
      (∏ cell ∈ Finset.univ.image (fun a : ρ.D => Contacts.Cell.vis 46 (ρ.ss a)),
        ((q : ℚ) * r cell.date)) ≤ Ph M ρ)
    (hleaf : ∀ H, Cls M H → ∀ (i : Fin q) (S : Finset Contacts.Cell),
      probability (fun y => H i y ∧ ∀ cell ∈ S, heldBy k y cell) ≤
        probability (H i) * ∏ cell ∈ S, r cell.date) :
    Lvl k Cls Ph B M := by
  intro ρ hρ H hH
  have h46 : ∀ a, ρ.tt a = 46 := fun a => by have := hρ a; omega
  have hn : BoxIH (fun _ : Fin q → Ticket → Prop => True) (fun _ : Bucket q => True) (fun _ => (1 : ℚ)) := by
    intro H' _
    show probability (fun b : Bucket q => history H' b ∧ True) ≤ probability (history H') * 1
    rw [mul_one]
    exact le_of_eq (prob_congr fun b => (and_true _).to_iff)
  set S : Finset Contacts.Cell :=
    Finset.univ.image (fun a : ρ.D => Contacts.Cell.vis 46 (ρ.ss a)) with hS
  have key := dedupe_cells_union k (fun _ => True) (fun _ => True) 1 (by norm_num) hn H
    S r (fun f => trivial) (hleaf H hH)
  have hiff : ∀ b : Bucket q, ρ.Rest k b ↔
      ((∀ cell ∈ S, cell.holds (Event.tapes k b)) ∧ True) := by
    intro b
    constructor
    · intro h
      refine ⟨fun cell hc => ?_, trivial⟩
      rw [hS] at hc
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
      have := h a
      rw [h46 a] at this
      exact this
    · rintro ⟨h, _⟩ a
      have := h _ (by rw [hS]; exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
      rw [h46 a]
      exact this
  calc probability (fun b : Bucket q => history H b ∧ ρ.Rest k b)
      = probability (fun b : Bucket q => history H b ∧
          ((∀ cell ∈ S, cell.holds (Event.tapes k b)) ∧ True)) :=
        prob_congr fun b => and_congr_right fun _ => hiff b
    _ ≤ probability (history H) * ((∏ cell ∈ S, ((q : ℚ) * r cell.date)) * 1) := key
    _ ≤ probability (history H) * Ph M ρ := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (hPh ρ h46) (probNN _)

/-- Downward induction over the levels. -/
theorem chain (k : Fin 3) {q : ℕ} (Cls : ℕ → (Fin q → Ticket → Prop) → Prop)
    (Ph : ℕ → RootFam → ℚ) (B : ℕ → ℕ) (M : ℕ) (hbase : Lvl k Cls Ph B M)
    (hstep : ∀ m, m < M → Lvl k Cls Ph B (m + 1) → Lvl k Cls Ph B m) :
    Lvl k Cls Ph B 0 := by
  have key : ∀ j, j ≤ M → Lvl k Cls Ph B (M - j) := by
    intro j
    induction j with
    | zero => intro _; simpa using hbase
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hstep (M - (j + 1)) (by omega)
      have e : M - (j + 1) + 1 = M - j := by omega
      rw [e] at h2
      exact h2 h1
  simpa using key M le_rfl

#print axioms chain
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
