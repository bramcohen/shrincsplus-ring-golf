import Alias29ContactsMasks

/-!
# Guard masks: union 15 is the guard, and the OR-convolution counts

Sites §5 (`docs/reduction/Uniform2754WorkerThreeEarlySites.md`, *Final column and ordinary words*)
and InteriorFold plan §3, *Guard*.  For a helper end `a` and the target end `b`, the mask `mask a b`
has bit `i` set iff `a` supplies requirement `i` of the guard (`Masks.supplies`): bit 0 `GuardS`,
bit 1 `GuardT`, bit 2 `GuardR ∨ GuardX false`, bit 3 `GuardR ∨ GuardX true`.

* `union_eq_15`: the bitwise union over a list of helpers is 15 iff every bit has a witness in it.
* `guard_iff_union`: `Guard a b` iff the union over all helpers is 15 (by `Masks.splitGuard`).
* `guard_select`: for any list `C` (the centres), `Guard a b` iff some list of at most four distinct
  helpers outside `C` brings the union of `C` to 15.  These are the selected non-centre witnesses.
* `mask_eq_zero_iff`: the mask is zero iff the helper does not `Affect` the target.
* `cnt_pair`, `cnt_tuples`, `cnt_stages`: with `conv v W z = Σ_{i ||| j = z} v i · W j` on masks
  below 16, the number of pairs or tuples with each union `z` is the OR-convolution of the counts.
  So `D(c,h)` for fixed `b` (before summing over `b`) is the count of `c` centre choices followed by
  `h` other choices with union 15 (`cnt_stages`: `step` iterated `c` times with `I_b`, then `h`
  times with `O_b`, from `e0`).
-/
namespace Short2755.Primary.RootGame.Alias29.Contacts.GuardMask
open Finset Masks
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Four bits as a number below 16. -/
def bits (b0 b1 b2 b3 : Bool) : ℕ := b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat

theorem bits_lt (b0 b1 b2 b3 : Bool) : bits b0 b1 b2 b3 < 16 := by
  revert b0 b1 b2 b3; decide

theorem testBit_bits (b0 b1 b2 b3 : Bool) (i : Fin 4) :
    (bits b0 b1 b2 b3).testBit i = ![b0, b1, b2, b3] i := by
  revert b0 b1 b2 b3 i; decide

/-- The guard mask of a helper end against the target end. -/
def mask (a b : End) : ℕ :=
  bits (decide (supplies a b 0)) (decide (supplies a b 1)) (decide (supplies a b 2))
    (decide (supplies a b 3))

theorem mask_lt (a b : End) : mask a b < 16 := bits_lt _ _ _ _

theorem testBit_mask (a b : End) (i : Fin 4) : (mask a b).testBit i = decide (supplies a b i) := by
  unfold mask
  rw [testBit_bits]
  fin_cases i <;> rfl

theorem eq15 : ∀ n < 16, (n = 15 ↔ ∀ i : Fin 4, n.testBit i = true) := by decide

variable {H : Type} (a : H → End) (b : End)

/-- The bitwise union of the masks of a list of helpers. -/
def union (l : List H) : ℕ := l.foldr (fun h acc => mask (a h) b ||| acc) 0

theorem union_lt (l : List H) : union a b l < 16 := by
  induction l with
  | nil => simp [union]
  | cons h l ih =>
    show mask (a h) b ||| union a b l < 2^4
    exact Nat.or_lt_two_pow (mask_lt _ _) ih

theorem testBit_union (l : List H) (k : ℕ) :
    (union a b l).testBit k = l.any (fun h => (mask (a h) b).testBit k) := by
  induction l with
  | nil => simp [union]
  | cons h l ih =>
    show (mask (a h) b ||| union a b l).testBit k = _
    rw [Nat.testBit_or, ih, List.any_cons]

theorem union_eq_15 (l : List H) :
    union a b l = 15 ↔ ∀ i : Fin 4, ∃ h ∈ l, supplies (a h) b i := by
  rw [eq15 _ (union_lt a b l)]
  refine forall_congr' fun i => ?_
  rw [testBit_union, List.any_eq_true]
  simp only [testBit_mask, decide_eq_true_eq]

theorem guard_iff_union [Fintype H] : Guard a b ↔ union a b (univ : Finset H).toList = 15 := by
  rw [splitGuard, union_eq_15]
  simp only [mem_toList, mem_univ, true_and]

/-- Guard with the centres `C` kept and at most four distinct other witnesses. -/
theorem guard_select [DecidableEq H] (C : List H) :
    Guard a b ↔ ∃ l : List H, l.length ≤ 4 ∧ l.Nodup ∧ (∀ h ∈ l, h ∉ C) ∧
      union a b (C ++ l) = 15 := by
  constructor
  · intro g
    have s := (splitGuard a b).mp g
    choose wit hw using s
    refine ⟨((List.ofFn wit).filter (fun h => decide (h ∉ C))).dedup, ?_, List.nodup_dedup _, ?_, ?_⟩
    · calc (((List.ofFn wit).filter (fun h => decide (h ∉ C))).dedup).length
          ≤ ((List.ofFn wit).filter (fun h => decide (h ∉ C))).length :=
            (List.dedup_sublist _).length_le
        _ ≤ (List.ofFn wit).length := (List.filter_sublist).length_le
        _ = 4 := List.length_ofFn
    · intro h hh
      have := (List.mem_filter.mp (List.mem_dedup.mp hh)).2
      simpa using this
    · rw [union_eq_15]
      intro i
      refine ⟨wit i, ?_, hw i⟩
      by_cases hc : wit i ∈ C
      · exact List.mem_append_left _ hc
      · refine List.mem_append_right _ (List.mem_dedup.mpr (List.mem_filter.mpr ⟨?_, ?_⟩))
        · exact List.mem_ofFn.mpr ⟨i, rfl⟩
        · simpa using hc
  · rintro ⟨l, -, -, -, u⟩
    rw [union_eq_15] at u
    rw [splitGuard]
    intro i
    obtain ⟨h, -, s⟩ := u i
    exact ⟨h, s⟩

theorem mask_eq_zero_iff (x y : End) : mask x y = 0 ↔ ¬ Affects x y := by
  have e : mask x y = 0 ↔ ∀ i : Fin 4, ¬ supplies x y i := by
    constructor
    · intro z i s
      have t := testBit_mask x y i
      rw [z, Nat.zero_testBit] at t
      simp [s] at t
    · intro n
      unfold mask
      have h0 := n 0; have h1 := n 1; have h2 := n 2; have h3 := n 3
      simp only [h0, h1, h2, h3, decide_false]
      rfl
  rw [e]
  unfold Affects supplies
  constructor
  · intro n hA
    rcases hA with r | s | t | ⟨v, xv⟩
    · exact n 2 (by simp [r])
    · exact n 0 (by simp [s])
    · exact n 1 (by simp [t])
    · cases v
      · exact n 2 (by simp [xv])
      · exact n 3 (by simp [xv])
  · intro nA i s
    apply nA
    fin_cases i <;> simp at s
    · exact Or.inr (Or.inl s)
    · exact Or.inr (Or.inr (Or.inl s))
    · rcases s with r | xv
      · exact Or.inl r
      · exact Or.inr (Or.inr (Or.inr ⟨false, xv⟩))
    · rcases s with r | xv
      · exact Or.inl r
      · exact Or.inr (Or.inr (Or.inr ⟨true, xv⟩))

/-! ### Counting by OR-convolution -/

/-- `step(v, W)[z] = Σ_{i ||| j = z} v[i] W[j]` on masks below 16. -/
def conv (v W : ℕ → ℕ) (z : ℕ) : ℕ :=
  ∑ i ∈ range 16, ∑ j ∈ range 16, if i ||| j = z then v i * W j else 0

/-- The number of elements with mask `z`. -/
def cnt {X : Type} [Fintype X] (m : X → ℕ) (z : ℕ) : ℕ := (univ.filter fun x => m x = z).card

/-- `e0`: one choice with mask 0. -/
def e0 (z : ℕ) : ℕ := if z = 0 then 1 else 0

theorem cnt_eq_sum {X : Type} [Fintype X] (m : X → ℕ) (z : ℕ) :
    cnt m z = ∑ x, if m x = z then 1 else 0 := by
  unfold cnt; rw [card_filter]

theorem sum_range16 {X : Type} [Fintype X] (m : X → ℕ) (hm : ∀ x, m x < 16) (g : ℕ → ℕ) :
    ∑ i ∈ range 16, cnt m i * g i = ∑ x, g (m x) := by
  simp_rw [cnt_eq_sum, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq (range 16) (m x) g]
  simp [hm x]

/-- Pairs: the count of each union is the convolution of the counts. -/
theorem cnt_pair {X Y : Type} [Fintype X] [Fintype Y] (m : X → ℕ) (n : Y → ℕ)
    (hm : ∀ x, m x < 16) (hn : ∀ y, n y < 16) (z : ℕ) :
    cnt (fun p : X × Y => m p.1 ||| n p.2) z = conv (cnt m) (cnt n) z := by
  unfold conv
  have inner : ∀ i, ∑ j ∈ range 16, (if i ||| j = z then cnt m i * cnt n j else 0) =
      cnt m i * ∑ y, (if i ||| n y = z then 1 else 0) := by
    intro i
    rw [← sum_range16 n hn (fun j => if i ||| j = z then 1 else 0), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split <;> simp [mul_comm]
  simp_rw [inner]
  rw [sum_range16 m hm (fun i => ∑ y, if i ||| n y = z then 1 else 0), cnt_eq_sum,
    Fintype.sum_prod_type]

theorem conv_comm (v W : ℕ → ℕ) (z : ℕ) : conv v W z = conv W v z := by
  unfold conv
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Nat.lor_comm, mul_comm]

/-- The union of the masks of a tuple. -/
def orTuple {X : Type} (m : X → ℕ) : {n : ℕ} → (Fin n → X) → ℕ
  | 0, _ => 0
  | _+1, x => m (x 0) ||| orTuple m (fun i => x i.succ)

theorem orTuple_lt {X : Type} (m : X → ℕ) (hm : ∀ x, m x < 16) :
    ∀ {n : ℕ} (x : Fin n → X), orTuple m x < 16
  | 0, _ => by simp [orTuple]
  | n+1, x => by
    show m (x 0) ||| orTuple m (fun i => x i.succ) < 2^4
    exact Nat.or_lt_two_pow (hm _) (orTuple_lt m hm _)

theorem cnt_congr {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (m : Y → ℕ) (z : ℕ) :
    cnt (fun x => m (e x)) z = cnt m z := by
  rw [cnt_eq_sum, cnt_eq_sum]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Appending `h` choices from an alphabet to any finite set of masked records iterates the
convolution `h` times. -/
theorem cnt_stages {T Y : Type} [Fintype T] [Fintype Y] (M : T → ℕ) (n : Y → ℕ)
    (hM : ∀ t, M t < 16) (hn : ∀ y, n y < 16) :
    ∀ (h : ℕ) (z : ℕ), cnt (fun p : T × (Fin h → Y) => M p.1 ||| orTuple n p.2) z =
      (fun v => conv v (cnt n))^[h] (cnt M) z := by
  intro h
  induction h generalizing T with
  | zero =>
    intro z
    simp only [Function.iterate_zero, id_eq]
    have e : (fun p : T × (Fin 0 → Y) => M p.1 ||| orTuple n p.2) =
        fun p => M ((Equiv.prodUnique T (Fin 0 → Y)) p) := by
      funext p; simp [orTuple]
    rw [e, cnt_congr]
  | succ h ih =>
    intro z
    let e : (T × Y) × (Fin h → Y) ≃ T × (Fin (h+1) → Y) :=
      { toFun := fun q => (q.1.1, Fin.cons q.1.2 q.2)
        invFun := fun p => ((p.1, p.2 0), fun i => p.2 i.succ)
        left_inv := fun q => by
          rcases q with ⟨⟨t, y⟩, x⟩
          simp only [Fin.cons_zero, Fin.cons_succ]
        right_inv := fun p => by
          rcases p with ⟨t, x⟩
          exact Prod.ext rfl (Fin.cons_self_tail x) }
    have k : (fun q => (fun p : T × (Fin (h+1) → Y) => M p.1 ||| orTuple n p.2) (e q)) =
        fun q : (T × Y) × (Fin h → Y) => (M q.1.1 ||| n q.1.2) ||| orTuple n q.2 := by
      funext q
      show M q.1.1 ||| orTuple n (Fin.cons q.1.2 q.2 : Fin (h+1) → Y) = _
      simp only [orTuple, Fin.cons_zero, Fin.cons_succ]
      rw [Nat.lor_assoc]
    rw [← cnt_congr e, k]
    rw [ih (fun q : T × Y => M q.1 ||| n q.2) (fun q => (Nat.or_lt_two_pow (n := 4) (hM q.1) (hn q.2) : _ < 2^4))]
    rw [show (cnt fun q : T × Y => M q.1 ||| n q.2) = conv (cnt M) (cnt n) from
      funext (cnt_pair M n hM hn)]
    rw [Function.iterate_succ_apply]

/-- `c` centre choices and then `h` other choices, from `e0`: Sites §5's recurrence. -/
theorem cnt_tuples {X Y : Type} [Fintype X] [Fintype Y] (m : X → ℕ) (n : Y → ℕ)
    (hm : ∀ x, m x < 16) (hn : ∀ y, n y < 16) (c h z : ℕ) :
    cnt (fun p : (Fin c → X) × (Fin h → Y) => orTuple m p.1 ||| orTuple n p.2) z =
      (fun v => conv v (cnt n))^[h] ((fun v => conv v (cnt m))^[c] e0) z := by
  rw [cnt_stages (orTuple m) n (orTuple_lt m hm) hn h z]
  suffices AB : cnt (orTuple m) = (fun v => conv v (cnt m))^[c] e0 by rw [AB]
  funext w
  have u := cnt_stages (fun _ : Unit => (0 : ℕ)) m (fun _ => by norm_num) hm c w
  have e0c : cnt (fun _ : Unit => (0 : ℕ)) = e0 := by
    funext z; unfold cnt e0; split <;> simp_all [eq_comm]
  rw [e0c] at u
  rw [← u]
  have k : (fun p : Unit × (Fin c → X) => (0 : ℕ) ||| orTuple m p.2) =
      fun p => orTuple m ((Equiv.uniqueProd (Fin c → X) Unit) p) := by
    funext p; simp
  rw [k, cnt_congr]

#print axioms guard_iff_union
#print axioms guard_select
#print axioms mask_eq_zero_iff
#print axioms cnt_pair
#print axioms cnt_stages
#print axioms cnt_tuples
end
end Short2755.Primary.RootGame.Alias29.Contacts.GuardMask
