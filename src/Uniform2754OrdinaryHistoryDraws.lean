import Uniform2754OrdinaryHistoryBundle
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Draws
open Contacts Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
variable {H : Type} [Fintype H] [DecidableEq H] {S U : Finset H} {o : Plan H}
  {C : Finset Wide.Ticket} {J h k : ℕ}

def assign (U : Finset H) (C : Finset Wide.Ticket) :=
  Fintype.piFinset (fun i : H => if i ∈ U then C.image some else {none})

def pick (U : Finset H) (C : Finset Wide.Ticket) : Bundle H where
  choices := (assign U C).image fun p => (p,1)
  low := by
    intro e he
    obtain ⟨_,_,rfl⟩ := mem_image.mp he
    exact zero_le_one

theorem safePick (sub : U ⊆ S) : safe (pick U C) S := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  intro i t h
  have n := Fintype.mem_piFinset.mp hp i
  by_cases x : i ∈ U
  · exact sub x
  change p i=some t at h
  simp [x,h] at n

theorem pickValue (matchable : ∀ i ∈ U,∃ t ∈ C,o i = some t) :
    1 ≤ value (pick U C) o := by
  let p : Plan H := fun i => if i ∈ U then o i else none
  have sub : subplan p o := by
    intro i t h
    unfold p at h
    split at h
    · exact h
    contradiction
  have mem : (p,1) ∈ (pick U C).choices := by
    refine mem_image.mpr ⟨p,Fintype.mem_piFinset.mpr (fun i => ?_),rfl⟩
    unfold p
    by_cases a : i ∈ U
    · obtain ⟨t,ht,e⟩ := matchable i a
      simp only [a,if_true,e]
      exact mem_image_of_mem _ ht
    simp [a]
  unfold value
  refine le_trans ?_ (single_le_sum (fun e he => ?_) mem)
  · exact (if_pos sub).symm.le
  split
  · exact (pick U C).low e he
  exact le_rfl

def heights (J : ℕ) (C : Finset Wide.Ticket) := C.image fun t => t.credit J
def ceiling (J : ℕ) (C : Finset Wide.Ticket) := (heights J C).sup id
def belowHeight (J : ℕ) (C : Finset Wide.Ticket) (h : ℕ) :=
  ((heights J C).filter (· < h)).sup id
def supportedAt (J : ℕ) (C : Finset Wide.Ticket) (h : ℕ) :=
  C.filter fun t => t.credit J = h
def live (J : ℕ) (C : Finset Wide.Ticket) (h : ℕ) :=
  (heights J C).filter fun v => 0 < v ∧ v ≤ h

def run (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move) :
    ℕ → ℕ → Finset H → ℕ → Bundle H
  | 0,_,_,_ => unit
  | n+1,h,S,k =>
    if k=0 then unit else
    match rule h k with
    | .stop => unit
    | .draw =>
      stack S (fun i => stack (live J C h)
        (fun v => join (pick {i} (supportedAt J C v)) (run J C rule n h (S.erase i) (k-v)))
        (fun v => ((min v k : ℕ):ℚ)/k) (by intros;positivity))
        (fun _ => 1) (by intros;exact zero_le_one)
    | .split c =>
      if k ≤ c*h then
        stack (S.powerset.filter fun U => U.card ≤ c)
          (fun U => join (pick U (supportedAt J C h))
            (if k ≤ U.card*h then unit else
              run J C rule n (belowHeight J C h) (S \ U) (k-U.card*h)))
          (fun _ => 1) (by intros;exact zero_le_one)
      else unit

omit [Fintype H] [DecidableEq H] in
theorem safeEnlarge {A : Bundle H} (ok : safe A U) (sub : U ⊆ S) : safe A S :=
  fun e he i t ht => sub (ok e he i t ht)

theorem safeRun (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n h : ℕ) (S : Finset H) (k : ℕ) : safe (run J C rule n h S k) S := by
  induction n generalizing h S k with
  | zero => exact safeUnit
  | succ n ih =>
    rw [run]
    split
    · exact safeUnit
    split
    · exact safeUnit
    · apply safeStack
      intro i hi
      apply safeStack
      intro v _
      exact safeJoin (safePick (singleton_subset_iff.mpr hi))
        (safeEnlarge (ih _ _ _) (erase_subset ..))
    split
    · apply safeStack
      intro V hv
      refine safeJoin (safePick (mem_powerset.mp (mem_filter.mp hv).1)) ?_
      split
      · exact safeUnit
      exact safeEnlarge (ih _ _ _) sdiff_subset
    exact safeUnit

#print axioms safeRun
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Draws
