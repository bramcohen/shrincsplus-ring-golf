import Uniform2754ChainRimFeature
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial





namespace MenuDP

abbrev Op := Cube →ₗ[ℚ] Cube

def op (r : ℕ → DuoCost) : Op where
  toFun := addTicket r
  map_add' := by
    intro x y
    funext n s j
    cases n with
    | zero => simp [addTicket]
    | succ n =>
      by_cases es : s=0 <;> by_cases ej : j=0 <;>
        simp [addTicket,addTerm,advance,es,ej] <;> ring
  map_smul' := by
    intro a x
    funext n s j
    cases n with
    | zero => simp [addTicket]
    | succ n =>
      by_cases es : s=0 <;> by_cases ej : j=0 <;>
        simp [addTicket,addTerm,advance,es,ej] <;> ring

variable {U V : Type}

def atLeaves (f : Quote U) (v : U → Cube) : Cube :=
  fun n s j => f (fun x => v x n s j)

def stack (M : U → Op) : List U → Op
  | [] => LinearMap.id
  | a::l => (M a).comp (stack M l)

theorem stackJoin (M : U → Op) (l t : List U) (x : Cube) :
    stack M (l++t) x = stack M l (stack M t x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append,stack,LinearMap.comp_apply,ih]

theorem leavesComm {f : Quote U} (h : FiniteQuote f) (v : U → Cube) (M : Op) :
    atLeaves f (fun a => M (v a)) = M (atLeaves f v) := by
  obtain ⟨I,L,w,x,e⟩ := h
  have eq (Z : U → Cube) : atLeaves f Z = ∑ i ∈ L,w i • Z (x i) := by
    funext n s j
    simp [atLeaves,e,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [eq,eq,map_sum]
  simp only [map_smul]

theorem sumRows {I : Type} (L : Finset I) (w : I → ℚ) (f : I → Cube) :
    (fun n s j => ∑ i ∈ L,w i * f i n s j) = ∑ i ∈ L,w i • f i := by
  funext n s j
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

structure Recipe where
  bands : ℕ → Finset ℕ
  down : ℕ → ℕ
  quote : ℕ → ℕ → Move
  take : ℕ → Op

def bake (R : Recipe) (x : Cube) : ℕ → ℕ → ℕ → Cube
  | 0,_,_ => x
  | n+1,h,k =>
    if k=0 then x else
    match R.quote h k with
    | .stop => x
    | .draw => ∑ v ∈ R.bands h, (((min v k : ℕ):ℚ)/k) •
        R.take v (bake R x n h (k-v))
    | .split c =>
      if k ≤ c*h then
        ∑ m ∈ range (c+1), (1/(m.factorial:ℚ)) •
          (stack R.take (List.replicate m h))
            (if k ≤ m*h then x else bake R x n (R.down h) (k-m*h))
      else x

def stamps (rule : ℕ → ℕ → Move) (M : ℕ → Op) : Recipe where
  bands := fun h => Wide.History2754.levels.filter (fun j => 0 < j ∧ j ≤ h)
  down := Wide.History2754.lower
  quote := rule
  take := M

def basket (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (M : Finset Wide.Ticket → Op) : Recipe where
  bands := Draws.live J C
  down := belowHeight J C
  quote := rule
  take := fun i => M (supportedAt J C i)

theorem repeats (M : U → Op) (a : V → U) (v : V) (m : ℕ) :
    stack M (List.replicate m (a v)) = stack (fun j => M (a j)) (List.replicate m v) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ,stack,ih]

theorem leq {I : Type} {f : Cube} {g : I → Cube} (L : Finset I) (w : I → ℚ) (F : I → Cube)
    (h : ∀ n s j,f n s j = ∑ i ∈ L,w i * F i n s j)
    (e : ∀ i ∈ L,w i • F i = g i) : f = ∑ i ∈ L,g i :=
  (funext fun n => funext fun s => funext fun j => h n s j).trans
    ((sumRows L w F).trans (sum_congr rfl e))

theorem buildScore (rule : ℕ → ℕ → Move) (M : ℕ → Op) (x : Cube)
    (n h k : ℕ) :
    atLeaves (scList rule n h k) (fun l => stack M l x) = bake (stamps rule M) x n h k := by
  induction n generalizing h k with
  | zero => rfl
  | succ n ih =>
    unfold stamps at ih
    rw [bake]
    simp only [scList,stamps]
    by_cases z : k=0
    · simp only [z,↓reduceIte]; rfl
    simp only [if_neg z]
    cases rule h k with
    | stop => rfl
    | draw =>
      let w := fun v => ((min v k:ℕ):ℚ)/k
      refine (sumRows _ w (fun v => atLeaves (scList rule n h (k-v))
        (fun l => stack M (v :: l) x))).trans ?_
      apply sum_congr rfl
      intro v _
      rw [←ih]
      exact congrArg (fun b : Cube => w v • b)
        (leavesComm (FiniteQuote.score rule n h (k-v)) (fun l => stack M l x) (M v))
    | split c =>
      by_cases ok : k ≤ c*h
      case neg => simp only [if_neg ok]; rfl
      let F := fun m => if k ≤ m*h then stack M (List.replicate m h) x else
        atLeaves (scList rule n (Wide.History2754.lower h) (k-m*h))
          (fun l => stack M (List.replicate m h ++ l) x)
      simp only [if_pos ok]
      refine leq _ (fun m => (1:ℚ)/m.factorial) F ?_ ?_
      · intro a b j
        apply sum_congr rfl
        intro m _
        by_cases y : k ≤ m*h <;> simp [F,y,atLeaves,div_eq_inv_mul]
      intro m _
      unfold F
      split
      · rfl
      rw [←ih]
      simp_rw [stackJoin]
      exact congrArg (fun b : Cube => ((1:ℚ)/m.factorial) • b)
        (leavesComm (FiniteQuote.score rule n (Wide.History2754.lower h) (k-m*h))
          (fun l => stack M l x) (stack M (List.replicate m h)))

theorem buildBasket (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move) (M : Finset Wide.Ticket → Op) (x : Cube)
    (n h k : ℕ) :
    atLeaves (stList J C rule n h k) (fun l => stack M l x) = bake (basket J C rule M) x n h k := by
  induction n generalizing h k with
  | zero => rfl
  | succ n ih =>
    unfold basket at ih
    rw [bake]
    simp only [stList,basket]
    by_cases z : k=0
    · simp only [z,↓reduceIte]; rfl
    simp only [if_neg z]
    cases rule h k with
    | stop => rfl
    | draw =>
      let w := fun v => ((min v k:ℕ):ℚ)/k
      refine (sumRows _ w (fun v => atLeaves (stList J C rule n h (k-v))
        (fun l => stack M (supportedAt J C v :: l) x))).trans ?_
      apply sum_congr rfl
      intro v _
      rw [←ih]
      exact congrArg (fun b : Cube => w v • b)
        (leavesComm (FiniteQuote.tickets J C rule n h (k-v)) (fun l => stack M l x) (M (supportedAt J C v)))
    | split c =>
      by_cases ok : k ≤ c*h
      case neg => simp only [if_neg ok]; rfl
      let F := fun m => if k ≤ m*h then stack M (List.replicate m (supportedAt J C h)) x else
        atLeaves (stList J C rule n (belowHeight J C h) (k-m*h))
          (fun l => stack M (List.replicate m (supportedAt J C h) ++ l) x)
      simp only [if_pos ok]
      refine leq _ (fun m => (1:ℚ)/m.factorial) F ?_ ?_
      · intro a b j
        apply sum_congr rfl
        intro m _
        by_cases y : k ≤ m*h <;> simp [F,y,atLeaves,div_eq_inv_mul]
      intro m _
      rw [←repeats M (supportedAt J C) h m]
      unfold F
      split
      · rfl
      rw [←ih]
      simp_rw [stackJoin]
      exact congrArg (fun b : Cube => ((1:ℚ)/m.factorial) • b)
        (leavesComm (FiniteQuote.tickets J C rule n (belowHeight J C h) (k-m*h))
          (fun l => stack M l x) (stack M (List.replicate m (supportedAt J C h))))

