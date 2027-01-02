import Uniform2754OrdinaryHistoryDiscountBoth
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Draws
open Contacts Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

section
structure Bundle (H : Type) where
  choices : Finset (Plan H × ℚ)
  low : ∀ e ∈ choices,0 ≤ e.2

variable {H I : Type} [Fintype H] [DecidableEq H] {S : Finset H}

def safe (A : Bundle H) (S : Finset H) :=
  ∀ e ∈ A.choices,∀ j t,e.1 j=some t → j ∈ S
def value (A : Bundle H) (o : Plan H) :=
  ∑ e ∈ A.choices, if subplan e.1 o then e.2 else 0

omit [Fintype H] [DecidableEq H] in
theorem nonneg (A : Bundle H) (o : Plan H) : 0 ≤ value A o := by
  refine sum_nonneg fun e he => ?_
  split
  · exact A.low e he
  exact le_rfl

def unit : Bundle H where
  choices := {(fun _ => none,1)}
  low := by simp

omit [Fintype H] [DecidableEq H] in
theorem safeUnit : safe unit S := by simp [safe,unit]
omit [Fintype H] [DecidableEq H] in
theorem unitValue (o : Plan H) : value unit o = 1 := by simp [value,unit,subplan]

def join (A B : Bundle H) : Bundle H where
  choices :=
    let s := (A.choices ×ˢ B.choices).filter agree
    (s.image unionOf).image (pool s)
  low := by
    intro i hi
    obtain ⟨o,_,rfl⟩ := mem_image.mp hi
    apply sum_nonneg
    intro v hv
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hv).1).1
    exact mul_nonneg (A.low _ ha) (B.low _ hb)

omit [DecidableEq H] in
theorem safeJoin {A B : Bundle H} (a : safe A S) (b : safe B S) : safe (join A B) S := by
  intro i hi
  obtain ⟨o,ho,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ho
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hv).1
  intro j t h
  change unionOf v j = some t at h
  unfold unionOf at h
  split at h
  · rename_i y hy
    exact a _ ha j y hy
  exact b _ hb j t h

omit [DecidableEq H] in
theorem joinValue (A B : Bundle H) (o : Plan H) :
    value (join A B) o = value A o * value B o := by
  let s := (A.choices ×ˢ B.choices).filter agree
  have h := aggregate s (fun i => if subplan i o then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at h
  unfold value
  rw [show (join A B).choices = (s.image unionOf).image (pool s) by rfl,h]
  unfold s
  rw [sum_filter,sum_product,sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  have m := meetOf (a,b) o
  simp only at m
  unfold payOf
  split_ifs <;> simp_all

abbrev Entry (I H : Type) := Σ _ : I, Plan H × ℚ
def layers (L : Finset I) (A : I → Bundle H) : Finset (Entry I H) :=
  L.sigma fun i => (A i).choices
def planOf (u : Entry I H) := u.2.1
def combine (W : I → ℚ) (E : Finset (Entry I H)) (o : Plan H) : Plan H × ℚ :=
  (o,∑ u ∈ E.filter (fun u => planOf u = o), W u.1 * u.2.2)

def stack (L : Finset I) (A : I → Bundle H) (W : I → ℚ) (l : ∀ i ∈ L,0 ≤ W i) :
    Bundle H where
  choices :=
    let E := layers L A
    (E.image planOf).image (combine W E)
  low := by
    intro e he
    obtain ⟨o,_,rfl⟩ := mem_image.mp he
    apply sum_nonneg
    intro u hu
    obtain ⟨hi,h⟩ := mem_sigma.mp (mem_filter.mp hu).1
    exact mul_nonneg (l _ hi) ((A _).low _ h)

omit [DecidableEq H] in
theorem safeStack {L : Finset I} {A : I → Bundle H} {W : I → ℚ} {l : ∀ i ∈ L,0 ≤ W i}
    (ok : ∀ i ∈ L,safe (A i) S) : safe (stack L A W l) S := by
  intro e he
  obtain ⟨o,ho,rfl⟩ := mem_image.mp he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ho
  obtain ⟨hi,h⟩ := mem_sigma.mp hu
  exact ok _ hi u.2 h

omit [DecidableEq H] in
theorem stackEval (L : Finset I) (A : I → Bundle H) (W : I → ℚ) (l : ∀ i ∈ L,0 ≤ W i)
    (F : Plan H → ℚ) :
    (∑ e ∈ (stack L A W l).choices,e.2*F e.1) =
    ∑ i ∈ L,W i * ∑ e ∈ (A i).choices,e.2*F e.1 := by
  let E := layers L A
  have inj : Function.Injective (combine W E) := fun _ _ h => congrArg Prod.fst h
  change (∑ e ∈ (E.image planOf).image (combine W E),e.2*F e.1) = _
  rw [sum_image inj.injOn]
  trans ∑ u ∈ E,W u.1*u.2.2*F (planOf u)
  · conv_rhs =>
      rw [←sum_fiberwise_of_maps_to (show ∀ u ∈ E,planOf u ∈ E.image planOf from
        fun u hu => mem_image_of_mem planOf hu)]
    apply sum_congr rfl
    intro i _
    simp only [combine,sum_mul]
    apply sum_congr rfl
    intro u hu
    rw [(mem_filter.mp hu).2]
  unfold E layers
  rw [sum_sigma]
  simp only [mul_sum,planOf,mul_assoc]

omit [DecidableEq H] in
theorem stackValue (L : Finset I) (A : I → Bundle H) (W : I → ℚ) (l : ∀ i ∈ L,0 ≤ W i)
    (o : Plan H) : value (stack L A W l) o = ∑ i ∈ L,W i * value (A i) o := by
  simpa only [value,mul_ite,mul_one,mul_zero] using
    stackEval L A W l (fun p => if subplan p o then 1 else 0)
end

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
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Draws
