import Mathlib.Data.List.Nodup

/-! Two-pass join selection. The lazy pass enumerates by half-step, then
the batch pass uses left-major order and reuses old pairs. All matching
tests are parameters so different row moduli use the same proof. -/

namespace Uniform2752.JoinReuse
set_option autoImplicit false

abbrev Pair := ℕ × ℕ
def time (p : Pair) := max (2*p.1) (2*p.2+1)

variable (ok : Pair → Bool) (nx ny : ℕ)

def step (s : ℕ) : List Pair :=
  if s % 2 = 0 then
    if s/2 < nx then
      ((List.range (min (s/2) ny)).map (fun j => (s/2,j))).filter ok
    else []
  else if s/2 < ny then
    ((List.range (min (s/2+1) nx)).map (fun j => (j,s/2))).filter ok
  else []

theorem step_nodup (s : ℕ) : (step ok nx ny s).Nodup := by
  unfold step
  split <;> split
  · exact (List.nodup_range.map (fun _ _ h => congrArg Prod.snd h)).filter _
  · exact List.nodup_nil
  · exact (List.nodup_range.map (fun _ _ h => congrArg Prod.fst h)).filter _
  · exact List.nodup_nil

theorem mem_step {p : Pair} {s : ℕ} :
    p ∈ step ok nx ny s ↔ p.1 < nx ∧ p.2 < ny ∧ ok p = true ∧ time p = s := by
  rcases p with ⟨x,y⟩
  unfold step
  split <;> split <;>
    simp [List.mem_filter, List.mem_map, time] <;>
    first | omega | (by_cases h : ok (x,y) = true <;> (simp [h]; all_goals omega))

/-- Exactly the root pairs skipped in recovery. -/
theorem rectangle (r : ℕ) (p : Pair) :
    p ∈ (List.range r).flatMap (step ok nx ny) ↔
      p.1 < nx ∧ p.2 < ny ∧ ok p = true ∧
      p.1 < (r+1)/2 ∧ p.2 < r/2 := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨s,hs,hp⟩
    obtain ⟨hx,hy,e,t⟩ := (mem_step ok nx ny).mp hp
    have lt := List.mem_range.mp hs
    unfold time at t
    exact ⟨hx,hy,e,by omega,by omega⟩
  · rintro ⟨hx,hy,e,hx',hy'⟩
    exact ⟨time p, List.mem_range.mpr (by unfold time; omega),
      (mem_step ok nx ny).mpr ⟨hx,hy,e,rfl⟩⟩

def first (cap : ℕ) :=
  ((List.range (nx+ny)).flatMap (step ok nx ny)).take cap

theorem first_nodup (cap : ℕ) : (first ok nx ny cap).Nodup := by
  apply List.Nodup.sublist (List.take_sublist _ _)
  refine List.nodup_flatMap.mpr ⟨fun s _ => step_nodup ok nx ny s, ?_⟩
  apply List.Pairwise.imp _ List.nodup_range
  intro a b ne
  apply List.disjoint_left.mpr
  intro p h g
  exact ne (((mem_step ok nx ny).mp h).2.2.2.symm.trans ((mem_step ok nx ny).mp g).2.2.2)

def rows (L R : List ℕ) :=
  L.flatMap fun x => (R.map (fun y => (x,y))).filter ok

theorem rows_nodup {L R : List ℕ} (hl : L.Nodup) (hr : R.Nodup) :
    (rows ok L R).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun x _ => ?_, ?_⟩
  · exact (hr.map (fun _ _ h => congrArg Prod.snd h)).filter _
  apply List.Pairwise.imp _ hl
  intro a b ne
  apply List.disjoint_left.mpr
  intro p h g
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  obtain ⟨y,_,e⟩ := List.mem_map.mp (List.mem_filter.mp g).1
  exact ne (congrArg Prod.fst e.symm)

/-- The search for a reusable pointer consults the frozen first list. -/
def store (A B : List Pair) := A ++ B.filter (fun p => decide (p ∉ A))

theorem mem_store {p : Pair} {A B : List Pair} :
    p ∈ store A B ↔ p ∈ A ∨ p ∈ B := by
  simp only [store, List.mem_append, List.mem_filter, decide_eq_true_eq]
  by_cases h : p ∈ A <;> simp [h]

theorem store_nodup {A B : List Pair} (ha : A.Nodup) (hb : B.Nodup) :
    (store A B).Nodup := by
  apply ha.append (hb.filter _)
  exact List.disjoint_left.mpr fun _ h g => (of_decide_eq_true (List.mem_filter.mp g).2) h

def selection (cap : ℕ) (L R : List ℕ) :=
  store (first ok nx ny cap) ((rows ok L R).take cap)

theorem selection_length (cap : ℕ) (L R : List ℕ) :
    (selection ok nx ny cap L R).length ≤ 2 * cap := by
  unfold selection store first
  rw [List.length_append, Nat.two_mul]
  exact Nat.add_le_add (List.length_take_le _ _) (Nat.le_trans (List.length_filter_le _ _)
    (List.length_take_le _ _))

theorem selection_nodup (cap : ℕ) {L R : List ℕ} (hl : L.Nodup) (hr : R.Nodup) :
    (selection ok nx ny cap L R).Nodup :=
  store_nodup (first_nodup ok nx ny cap) ((rows_nodup ok hl hr).sublist (List.take_sublist _ _))

/-- With distinct stored packets, a repeated value in a list of actual
entries is witnessed by two different selected addresses. -/
theorem twin {X V : Type} {S : List Pair} (nd : S.Nodup)
    (addr : Pair → X) (val : X → V)
    (inj : ∀ a ∈ S, ∀ b ∈ S, addr a = addr b → a = b)
    (bad : ¬ (S.map (fun p => val (addr p))).Nodup) :
    ∃ a ∈ S, ∃ b ∈ S, addr a ≠ addr b ∧ val (addr b) = val (addr a) := by
  by_contra no
  apply bad
  apply (List.nodup_map_iff_inj_on nd).mpr
  intro a ha b hb e
  apply inj a ha b hb
  by_contra ne
  exact no ⟨a,ha,b,hb,ne,e.symm⟩

#print axioms rectangle
#print axioms selection_nodup
#print axioms selection_length
#print axioms twin
end Uniform2752.JoinReuse
