import Uniform2752InteriorHistoryTape
import Uniform2752InteriorBandMixShape

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 8000

/-! A fresh dummy bit allows a fixed history to use a uniform
45-turn tape and an independent complete terminal column. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law
open Finset Contacts PhysicalRanks Paths Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 1000000

abbrev Remainder (k : Fin 3) := Fin (Event.width k) × Column × Event.Other k

def lastBit : Bool × Bits 44 ≃ Bits 45 := Fin.snocEquiv (fun _ : Fin 45 => Bool)

def toggle (used : Bool) (p : Bool × Bool) := if used then p.swap else p

def rearrange (k : Fin 3) (used : Bool) :
    NonVector k × Bool ≃ (Bool × Bits 44) × Remainder k where
  toFun p :=
    let t := toggle used (p.2,p.1.2.1.1)
    ((t.1,p.1.1.2),p.1.1.1,(t.2,p.1.2.1.2),p.1.2.2)
  invFun z :=
    let t := toggle used (z.1.1,z.2.2.1.1)
    (((z.2.1,z.1.2),(t.2,z.2.2.1.2),z.2.2.2),t.1)
  left_inv p := by cases used <;> rfl
  right_inv z := by cases used <;> rfl

def helperTape (k : Fin 3) (used : Bool) : NonVector k × Bool ≃ Bits 45 × Remainder k :=
  (rearrange k used).trans (Equiv.prodCongr lastBit (Equiv.refl _))

variable {k : Fin 3} {q : ℕ}

theorem tape_early (x : NonVector k) (d used : Bool) (i : Fin 44) :
    (helperTape k used (x,d)).1 i.castSucc = x.1.2 i := by
  change Fin.snoc (α := fun _ => Bool) x.1.2 (toggle used (d,x.2.1.1)).1 i.castSucc = _
  simp

theorem tape_last (x : NonVector k) (d used : Bool) :
    (helperTape k used (x,d)).1 (Fin.last 44) = if used then x.2.1.1 else d := by
  change Fin.snoc (α := fun _ => Bool) x.1.2 (toggle used (d,x.2.1.1)).1 (Fin.last 44) = _
  rw [Fin.snoc_last]
  cases used <;> rfl

theorem column_first (x : NonVector k) (d used : Bool) :
    (helperTape k used (x,d)).2.2.1.1 = if used then d else x.2.1.1 := by
  cases used <;> rfl

abbrev GuardData (k : Fin 3) (q : ℕ) := (Fin q → Remainder k) × NonVector k

def augmented (k : Fin 3) (used : Fin q → Bool) :
    Outside k q × Bits q ≃ (Fin q → Bits 45) × GuardData k q where
  toFun p := (fun i => (helperTape k (used i) (p.1.1 i,p.2 i)).1,
    (fun i => (helperTape k (used i) (p.1.1 i,p.2 i)).2),p.1.2)
  invFun z := ((fun i => ((helperTape k (used i)).symm (z.1 i,z.2.1 i)).1,z.2.2),
    fun i => ((helperTape k (used i)).symm (z.1 i,z.2.1 i)).2)
  left_inv p := by simp
  right_inv z := by simp

/-- The guard observes the first column bit only outside the fixed set. -/
def visible (used : Fin q → Bool) (r : GuardData k q) : GuardData k q :=
  (fun l => let x := r.1 l;
            (x.1, (if used l then false else x.2.1.1, x.2.1.2), x.2.2), r.2)

def original (o : Outside k q) : GuardData k q :=
  (fun l => ((o.1 l).1.1, (o.1 l).2), o.2)

theorem visible_eq (used : Fin q → Bool) (o : Outside k q) (d : Bits q) :
    visible used (augmented k used (o,d)).2 = visible used (original o) := by
  refine Prod.ext ?_ rfl
  funext l
  dsimp only [visible,augmented,original,Equiv.coe_fn_mk]
  cases used l <;> rfl

theorem fixed_read (x : NonVector k) (d used : Bool) (j : Fin 45)
    (reads : j.val = 44 → used = true) :
    (helperTape k used (x,d)).1 j = (lastBit (x.2.1.1,x.1.2)) j := by
  revert reads
  refine Fin.lastCases ?_ (fun i => ?_) j
  · intro h
    rw [tape_last,if_pos (h rfl)]
    change _ = Fin.snoc (α := fun _ => Bool) x.1.2 x.2.1.1 (Fin.last 44)
    rw [Fin.snoc_last]
  · intro _
    rw [tape_early]
    change _ = Fin.snoc (α := fun _ => Bool) x.1.2 x.2.1.1 i.castSucc
    simp

/-- A fixed set computed solely from the interval specification. -/
def readsLast {I : Type} (D : Intervals I (Fin q) 45) (l : Fin q) : Bool :=
  decide (∃ i, D.label i = l ∧ ∃ j : Fin (D.len i), D.start i + j.val = 44)

private theorem avg_instance {X : Type} {a b : Fintype X} {f : X → ℚ} :
    @avg X a f = @avg X b f := by
  rw [Subsingleton.elim a b]

variable {I : Type} [Fintype I]

def OriginalCover (D : Intervals I (Fin q) 45) (rest : Outside k q → ℚ)
    (w : GuardData k q → ∀ i, Bits (D.len i) → ℚ) (C : GuardData k q → ℚ) : Prop :=
  ∀ o,
    let v := visible (readsLast D) (original o)
    rest o ≤ (∏ i, w v i (fun j =>
         let x := o.1 (D.label i)
         lastBit (x.2.1.1,x.1.2) (D.slot ⟨i,j⟩).2)) * C v

def afterWords (D : Intervals I (Fin q) 45)
    (w : GuardData k q → ∀ i, Bits (D.len i) → ℚ) (C : GuardData k q → ℚ)
    (r : GuardData k q) :=
  let v := visible (readsLast D) r
  (∏ i, avg (w v i)) * C v

/-- Average the words before the helper owners. Interval functions
may read the visible remainder, while the sites come from D alone. -/
theorem original_cover (D : Intervals I (Fin q) 45)
    (rest : Outside k q → ℚ) (w : GuardData k q → ∀ i, Bits (D.len i) → ℚ)
    (C : GuardData k q → ℚ) (cover : OriginalCover D rest w C) :
    avg rest ≤ avg (afterWords D w C) := by
  let F := fun (r : GuardData k q) (b : Fin q → Bits 45) =>
    let v := visible (readsLast D) r
    (∏ i, w v i (fun j => b (D.label i) (D.slot ⟨i,j⟩).2)) * C v
  let E := (augmented k (readsLast D)).trans (Equiv.prodComm _ _)
  have step (o : Outside k q) (d : Bits q) : rest o ≤ Function.uncurry F (E (o,d)) := by
    change rest o ≤ F (augmented k (readsLast D) (o,d)).2 (augmented k (readsLast D) (o,d)).1
    dsimp only [F]
    rw [visible_eq]
    refine (cover o).trans_eq (congrArg (· * C (visible (readsLast D) (original o))) ?_)
    refine prod_congr rfl fun i _ => congrArg (w _ i) ?_
    funext j
    exact (fixed_read (o.1 (D.label i)) (d (D.label i)) (readsLast D (D.label i))
      (D.slot ⟨i,j⟩).2 (by intro h; unfold readsLast; exact @decide_eq_true _ (Classical.propDecidable _) ⟨i,rfl,j,h⟩)).symm
  rw [← avg_fst (Y := Bits q) rest]
  refine (avg_mono (fun p : Outside k q × Bits q => step p.1 p.2)).trans_eq ?_
  refine (avg_transport E (Function.uncurry F)).trans ?_
  rw [avg_prod]
  refine congrArg avg (funext fun r => ?_)
  dsimp only [Function.uncurry,F,afterWords]
  rw [avg_times]
  refine congrArg (· * C (visible (readsLast D) r)) ?_
  have factor := D.factors (w (visible (readsLast D) r))
  exact avg_instance.trans factor

abbrev Columns (k : Fin 3) (q : ℕ) :=
  (Fin q → Column × Event.Other k) × NonVector k

def splitOwners (k : Fin 3) (q : ℕ) :
    GuardData k q ≃ (Fin q → Fin (Event.width k)) × Columns k q where
  toFun r := (fun l => (r.1 l).1, (fun l => (r.1 l).2), r.2)
  invFun z := (fun l => (z.1 l,z.2.1 l), z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem avg_rectangle {X Y : Type} [Fintype X] [Fintype Y] (A : X → ℚ) (C : Y → ℚ) :
    avg (fun z : X × Y => A z.1 * C z.2) = avg A * avg C := by
  rw [avg_prod]
  have inner (x : X) : avg (fun y => A x * C y) = A x * avg C := by
    unfold avg
    rw [← mul_sum,mul_div_assoc]
  simp_rw [inner]
  exact avg_times A _

#print axioms avg_rectangle

theorem owner_product (g : GuardData k q → ℚ)
    (h : Fin q → Fin (Event.width k) → ℚ) (K : Columns k q → ℚ)
    (bound : ∀ r, g r ≤ (∏ l, h l (r.1 l).1) * K (splitOwners k q r).2) :
    avg g ≤ (∏ l, avg (h l)) * avg K := by
  let A := fun x : Fin q → Fin (Event.width k) => ∏ l, h l (x l)
  refine (avg_mono bound).trans_eq ?_
  refine (avg_transport (splitOwners k q) (fun z => A z.1 * K z.2)).trans ?_
  refine (avg_rectangle A K).trans (congrArg (· * avg K) ?_)
  have factor := avg_factors (B := fun _ : Fin q => Fin (Event.width k)) h
  exact avg_instance.trans factor

#print axioms owner_product
#print axioms visible_eq
#print axioms fixed_read
#print axioms original_cover

theorem tape_bound (used : Fin q → Bool) (g : Outside k q → ℚ)
    (A : (Fin q → Bits 45) → ℚ) (C : GuardData k q → ℚ)
    (cover : ∀ o d, g o ≤ A (augmented k used (o,d)).1 * C (augmented k used (o,d)).2) :
    avg g ≤ avg A * avg C := by
  rw [← avg_fst (Y := Bits q) g]
  refine (avg_mono (fun p : Outside k q × Bits q => cover p.1 p.2)).trans_eq ?_
  refine (avg_transport (augmented k used) (fun z => A z.1 * C z.2)).trans ?_
  exact avg_rectangle A C

#print axioms tape_early
#print axioms tape_last
#print axioms column_first
#print axioms tape_bound

variable {T : Fin 11 → Type} [∀ i, Fintype (T i)]

/-- Interval tests may depend on the visible guard data, including owners.
The owner estimate is required after taking each word average. -/
theorem positive_product (label : Outside k q → ∀ i, T i → Fin q)
    (inj : ∀ o i, Function.Injective (label o i))
    (test : ∀ i, Digit i → (T i → Digit i) → ℚ)
    (nn : ∀ i t v, 0 ≤ test i t v)
    (g : Bucket q → Ticket → ℚ) (rest : Outside k q → ℚ)
    (vectors : ∀ o a r, Function.uncurry g ((splitAll k q).symm (o,a,r)) ≤
      (∏ i, test i (r i) (fun x => a (label o i x) i)) * rest o)
    (D : Intervals I (Fin q) 45)
    (w : GuardData k q → ∀ i, Bits (D.len i) → ℚ) (C : GuardData k q → ℚ)
    (turns : OriginalCover D rest w C)
    (h : Fin q → Fin (Event.width k) → ℚ) (K : Columns k q → ℚ)
    (owners : ∀ r, afterWords D w C r ≤ (∏ l, h l (r.1 l).1) * K (splitOwners k q r).2) :
    avg (fun a => avg (g a)) ≤ ((∏ l, avg (h l)) * avg K) *
      ∏ i, avg (fun v : T i → Digit i => avg (fun t => test i t v)) := by
  refine (vector_bound label inj test g rest vectors).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact (original_cover D rest w C turns).trans (owner_product _ h K owners)
  · refine prod_nonneg fun i _ => ?_
    unfold avg
    exact div_nonneg (sum_nonneg fun v _ => div_nonneg
      (sum_nonneg fun t _ => nn i t v) (by positivity)) (by positivity)

#print axioms positive_product
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law

/-! A fixed orientation is a permutation of target words. The first
true bit ignores later bits. If all are false, one helper bit
distinguishes the two equally weighted alternatives. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law.Near
open Finset Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 800000

def oriented (b : Bool) (n : ℕ) : Bits n ≃ Bits n where
  toFun w i := decide (w i = b)
  invFun w i := decide (w i = b)
  left_inv w := by
    funext i
    change decide (decide (w i = b) = b) = w i
    cases b <;> cases w i <;> rfl
  right_inv w := by
    funext i
    change decide (decide (w i = b) = b) = w i
    cases b <;> cases w i <;> rfl

def seen (i : ℕ) : Bits (i+1) := fun j => decide (j.val = i)

def free {z i : ℕ} (h : i ≤ z) (w : Bits (z+1)) :=
  (fun j : Fin (i+1) => w (Fin.castLE (Nat.succ_le_succ h) j)) = seen i

theorem free_probability {z i : ℕ} (h : i ≤ z) (b : Bool) :
    avg (fun w => if free h (oriented b (z+1) w) then (1 : ℚ) else 0) = 1 / 2^(i+1) := by
  let f := Fin.castLE (Nat.succ_le_succ h)
  have inj : Function.Injective f := by
    intro x y e
    have same := congrArg Fin.val e
    exact Fin.ext same
  refine (avg_transport (oriented b (z+1))
    (fun w => if free h w then (1 : ℚ) else 0)).trans ?_
  change (avg (fun w : Bits (z+1) =>
    if (fun j : Fin (i+1) => w (f j)) = seen i then (1 : ℚ) else 0)) = _
  have restrict := avg_restrict f inj (fun w => if w = seen i then (1 : ℚ) else 0)
  refine (avg_instance.trans restrict).trans ?_
  exact avg_instance.trans (avg_prescribed (seen i))

theorem endpoint_probability (z : ℕ) (b helper : Bool) :
    avg (fun p : Bits (z+1) × Bool =>
      if oriented b (z+1) p.1 = (fun _ => false) ∧ p.2 = helper then (1 : ℚ) else 0) =
      1 / 2^(z+2) := by
  rw [avg_prod]
  have eq (w : Bits (z+1)) :
      avg (fun a : Bool => if oriented b (z+1) w = (fun _ => false) ∧ a = helper
        then (1 : ℚ) else 0) =
      (if oriented b (z+1) w = (fun _ => false) then (1 : ℚ) else 0) / 2 := by
    by_cases h : oriented b (z+1) w = (fun _ => false) <;> simp [h,avg]
  simp_rw [eq]
  have base := (avg_transport (oriented b (z+1))
    (fun w => if w = (fun _ => false) then (1 : ℚ) else 0)).trans
      (avg_prescribed (n := z+1) (fun _ => false))
  unfold avg at base ⊢
  rw [← sum_div,div_right_comm,base,div_div,pow_succ _ (z+1)]

theorem free_units (i : ℕ) (hi : i ≤ 5) :
    (1 : ℚ) / 2^(i+1) = (2:ℚ)^(6-i) / 128 := by
  interval_cases i <;> norm_num

theorem endpoint_units (z : ℕ) (hz : z ≤ 5) :
    (1 : ℚ) / 2^(z+2) = (2:ℚ)^(5-z) / 128 := by
  interval_cases z <;> norm_num

theorem total_units (z : ℕ) (hz : z ≤ 5) :
    (∑ i ∈ range (z+1), 2^(6-i)) + 2*2^(5-z) = (128 : ℕ) := by
  interval_cases z <;> decide +kernel

#print axioms free_probability
#print axioms endpoint_probability
#print axioms free_units
#print axioms endpoint_units
#print axioms total_units
end

/-! Each alternative receives contributions from every admissible
age before the change code is forgotten. -/
noncomputable section
open Finset Contacts Paths Batch
set_option maxHeartbeats 800000
open Uniform2752InteriorBandFirstTerms

theorem normalize_list {X : Type} (l : List X) (w : X → ℚ) (u : X → ℕ)
    (price : ∀ a ∈ l, w a = (u a : ℚ) / 128) :
    (l.map w).sum = ((l.map u).sum : ℚ) / 128 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    rw [price a (by simp),ih (fun x hx => price x (by simp [hx]))]

theorem plain_sum (v : ℕ) (xs : List ℕ) (len : xs.length ≤ 6) :
    (v : ℚ) + (xs.zipIdx.map (fun a => (a.1 : ℚ) * (1 / 2^(a.2+2)))).sum =
      (unchanged v xs : ℚ) / 128 := by
  unfold unchanged
  rw [Nat.cast_add,add_div,Nat.cast_mul]
  congr 1
  · push_cast; ring
  · refine normalize_list _ _ _ ?_
    rintro ⟨x,i⟩ mem
    have hi : xs[i]? = some x := by simpa [List.mem_zipIdx_iff_getElem?] using mem
    have lt : i < xs.length := (List.getElem?_eq_some_iff.mp hi).choose
    dsimp only
    rw [endpoint_units i (by omega),Nat.cast_mul,Nat.cast_pow]
    push_cast
    ring

theorem released_sum (xs : List ℕ) (i : ℕ) (hi : i ≤ 5) :
    (xs.zipIdx.map (fun a => if i ≤ a.2 then (a.1 : ℚ) * (1 / 2^(i+1)) else 0)).sum =
      (released xs i : ℚ) / 128 := by
  refine normalize_list _ _ (fun a : ℕ × ℕ => if i ≤ a.2 then a.1 * 2^(6-i) else 0) ?_
  intro a _
  split
  · rw [free_units i hi]
    push_cast
    ring
  · simp

theorem forced_sum (xs : List ℕ) (i : ℕ) (hi : i ≤ 5) :
    (xs.getD i 0 : ℚ) * (1 / 2^(i+2)) = (compulsory xs i : ℚ) / 128 := by
  rw [endpoint_units i hi,compulsory]
  push_cast
  ring

#print axioms normalize_list
#print axioms plain_sum
#print axioms released_sum
#print axioms forced_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law.Near
