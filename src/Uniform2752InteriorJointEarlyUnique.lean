import Uniform2752InteriorJointSlot
import Uniform2752InteriorBandActual

/-! JointEarlyUnique2752 (InteriorJointFourClosure2752 §3.3 step 12.A, M4).
`polynomial` lists each key at most once: the fuel-20 merge sort orders the
at most 62,031 terms of `split`, and `resolve` keeps one term per run of equal
keys. Two weight lists representing the same marker set are permutations of
each other and share their key, so an early coefficient is a single listed
value and is bounded by the ordinary coefficient `Sieve.Later.coeff`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint
open Contacts Uniform2752InteriorBandTariff
open scoped Classical
set_option autoImplicit false

section Merging
variable {α : Type} (le : α → α → Bool)

theorem mergePerm : ∀ (f : ℕ) (xs ys : List α), (merge le f xs ys).Perm (xs ++ ys)
  | 0, xs, ys => by simp [merge]
  | _+1, [], ys => by simp [merge]
  | _+1, _::_, [] => by simp [merge]
  | f+1, x::xs, y::ys => by
    simp only [merge]
    split
    · exact (mergePerm f xs (y::ys)).cons x
    · exact ((mergePerm f (x::xs) ys).cons y).trans List.perm_middle.symm

variable {le}
variable (total : ∀ a b, le a b = false → le b a = true)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
include total trans

theorem mergeSorted : ∀ (f : ℕ) (xs ys : List α), xs.length + ys.length ≤ f →
    xs.Pairwise (fun a b => le a b = true) → ys.Pairwise (fun a b => le a b = true) →
    (merge le f xs ys).Pairwise (fun a b => le a b = true)
  | 0, xs, ys, h, _, _ => by
    rw [List.length_eq_zero_iff.mp (by omega : xs.length = 0),
      List.length_eq_zero_iff.mp (by omega : ys.length = 0)]
    simp [merge]
  | _+1, [], ys, _, _, hy => by simpa [merge] using hy
  | _+1, _::_, [], _, hx, _ => by simpa [merge] using hx
  | f+1, x::xs, y::ys, h, hx, hy => by
    simp only [merge]
    split
    · rename_i hxy
      refine List.Pairwise.cons ?_ (mergeSorted f xs (y::ys) (by simp at h ⊢; omega)
        (List.pairwise_cons.mp hx).2 hy)
      intro z hz
      rcases List.mem_append.mp ((mergePerm le f xs (y::ys)).subset hz) with hz | hz
      · exact (List.pairwise_cons.mp hx).1 z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact trans _ _ _ hxy ((List.pairwise_cons.mp hy).1 z hz)
    · rename_i hxy
      have hyx := total _ _ (Bool.eq_false_iff.mpr hxy)
      refine List.Pairwise.cons ?_ (mergeSorted f (x::xs) ys (by simp at h ⊢; omega)
        hx (List.pairwise_cons.mp hy).2)
      intro z hz
      rcases List.mem_append.mp ((mergePerm le f (x::xs) ys).subset hz) with hz | hz
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact hyx
        · exact trans _ _ _ hyx ((List.pairwise_cons.mp hx).1 z hz)
      · exact (List.pairwise_cons.mp hy).1 z hz

end Merging

section Halving
variable {α : Type}

theorem halvePerm : ∀ xs : List α, ((halve xs).1 ++ (halve xs).2).Perm xs
  | [] => by simp [halve]
  | [_] => by simp [halve]
  | x::y::rest => by
    simp only [halve, List.cons_append]
    exact ((List.perm_middle.trans ((halvePerm rest).cons y)).cons x)

theorem halveLen : ∀ xs : List α,
    (halve xs).1.length ≤ (xs.length+1)/2 ∧ (halve xs).2.length ≤ xs.length/2
  | [] => by simp [halve]
  | [_] => by simp [halve]
  | _::_::rest => by
    have := halveLen rest
    simp only [halve, List.length_cons]
    omega

end Halving

section Sorting
variable {α : Type} (le : α → α → Bool)

theorem msortPerm : ∀ (f : ℕ) (xs : List α), (msort le f xs).Perm xs
  | 0, xs => by simp [msort]
  | f+1, xs => by
    unfold msort
    split
    · exact List.Perm.refl _
    · exact List.Perm.refl _
    · exact (mergePerm le _ _ _).trans
        (((msortPerm f _).append (msortPerm f _)).trans (halvePerm xs))

variable {le}
variable (total : ∀ a b, le a b = false → le b a = true)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
include total trans

theorem msortSorted : ∀ (f : ℕ) (xs : List α), xs.length ≤ 2^f →
    (msort le f xs).Pairwise (fun a b => le a b = true)
  | 0, xs, h => by
    simp only [msort]
    match xs, h with
    | [], _ => exact List.Pairwise.nil
    | [_], _ => exact List.pairwise_singleton _ _
  | f+1, xs, h => by
    unfold msort
    split
    · exact List.Pairwise.nil
    · exact List.pairwise_singleton _ _
    · have hl := halveLen xs
      have hp := (halvePerm xs).length_eq
      rw [List.length_append] at hp
      have pw : 2^(f+1) = 2 * 2^f := by ring
      refine mergeSorted total trans _ _ _ ?_
        (msortSorted f _ (by omega)) (msortSorted f _ (by omega))
      rw [(msortPerm le f _).length_eq, (msortPerm le f _).length_eq]
      omega

end Sorting

/-- The key `resolve` sorts and merges by. -/
def termKey (kv : List ℕ × ℕ) : ℕ := keyOf (kv.1.map code)

theorem keyOfSum (l : List ℕ) : keyOf l = (l.map (5 ^ ·)).sum := by
  have gen : ∀ (s : ℕ) (l : List ℕ),
      l.foldl (fun s c => s + 5 ^ c) s = s + (l.map (5 ^ ·)).sum := by
    intro s l
    induction l generalizing s with
    | nil => simp
    | cons x l ih => rw [List.foldl_cons, ih]; simp; ring
  simpa [keyOf] using gen 0 l

theorem keyPerm {J J' : List ℕ} (h : J.Perm J') : keyOf (J.map code) = keyOf (J'.map code) := by
  rw [keyOfSum, keyOfSum]
  exact ((h.map code).map _).sum_eq

/-- The fold step of `resolve`. -/
def runStep (kv : List ℕ × ℕ) (acc : List (List ℕ × ℕ) × Option ℕ) : List (List ℕ × ℕ) × Option ℕ :=
  match acc.2 with
  | some k' => if k' = keyOf (kv.1.map code) then (kv :: acc.1.drop 1, some (keyOf (kv.1.map code)))
      else (kv :: acc.1, some (keyOf (kv.1.map code)))
  | none => (kv :: acc.1, some (keyOf (kv.1.map code)))

theorem runFold (l : List (List ℕ × ℕ)) (sorted : l.Pairwise (fun a b => termKey a ≤ termKey b)) :
    let r := l.foldr runStep ([], none)
    (∀ e ∈ r.1, e ∈ l) ∧ r.1.Pairwise (fun a b => termKey a < termKey b) ∧
      r.2 = l.head?.map termKey ∧ r.1.head?.map termKey = r.2 := by
  induction l with
  | nil => simp
  | cons kv l ih =>
    obtain ⟨sub, pw, hd, hd'⟩ := ih (List.pairwise_cons.mp sorted).2
    have low : ∀ e ∈ (l.foldr runStep ([], none)).1, termKey kv ≤ termKey e :=
      fun e he => (List.pairwise_cons.mp sorted).1 e (sub e he)
    simp only [List.foldr_cons]
    generalize hr : l.foldr runStep ([], none) = r at sub pw hd hd' low
    obtain ⟨acc, o⟩ := r
    simp only at sub pw hd hd' low
    cases l with
    | nil =>
      simp at hd
      subst hd
      cases acc with
      | nil => simp [runStep, termKey]
      | cons a acc => simp at hd'
    | cons kv' l =>
      simp only [List.head?_cons, Option.map_some] at hd
      subst hd
      cases acc with
      | nil => simp at hd'
      | cons a acc =>
        simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hd'
        have tail : ∀ e ∈ acc, termKey a < termKey e := (List.pairwise_cons.mp pw).1
        by_cases e : termKey kv' = termKey kv
        · have e' : termKey kv' = keyOf (kv.1.map code) := e
          simp only [runStep, if_pos e', List.drop_one, List.tail_cons]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (sub x (List.mem_cons_of_mem _ hx))
          · refine List.Pairwise.cons (fun x hx => ?_) (List.pairwise_cons.mp pw).2
            have := tail x hx
            rw [hd', e] at this
            exact this
          · simp [termKey]
          · simp [termKey]
        · have e' : ¬ termKey kv' = keyOf (kv.1.map code) := e
          simp only [runStep, if_neg e']
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (sub x hx)
          · refine List.Pairwise.cons (fun x hx => ?_) pw
            have ka : termKey kv < termKey a :=
              lt_of_le_of_ne (low a List.mem_cons_self) fun h => e (hd'.symm.trans h.symm)
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ka
            · exact ka.trans (tail x hx)
          · simp [termKey]
          · simp [termKey]

/-- Every term of `resolve` comes from its input, and its keys increase. -/
theorem resolveKeys (T : List (List ℕ × ℕ)) (h : T.length ≤ 2^20) :
    (∀ e ∈ resolve T, e ∈ T) ∧ (resolve T).Pairwise (fun a b => termKey a < termKey b) := by
  let le := fun x y : List ℕ × ℕ => decide (keyOf (x.1.map code) ≤ keyOf (y.1.map code))
  have total : ∀ a b, le a b = false → le b a = true := by
    intro a b h
    simp only [le, decide_eq_false_iff_not, decide_eq_true_eq] at h ⊢
    omega
  have trans : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    intro a b c h1 h2
    simp only [le, decide_eq_true_eq] at h1 h2 ⊢
    omega
  have sorted := msortSorted total trans 20 T h
  have perm := msortPerm le 20 T
  have sorted' : (msort le 20 T).Pairwise (fun a b => termKey a ≤ termKey b) :=
    sorted.imp fun {a b} hab => by simpa [le, termKey] using hab
  obtain ⟨sub, pw, _, _⟩ := runFold _ sorted'
  exact ⟨fun e he => perm.subset (sub e he), pw⟩

section Lengths

theorem tsetFold (l : List (List ℕ × ℕ)) (g : List ℕ × ℕ → List ℕ × ℕ) (T : List (List ℕ × ℕ)) :
    (l.foldl (fun T Ja => tset T (g Ja).1 (g Ja).2) T).length = T.length + l.length := by
  induction l generalizing T with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih]; simp [tset]; omega

theorem chooseLe (K : Consts) (q c top limit : ℕ) : choose K q c top limit ≤ limit := by
  unfold choose
  have gen : ∀ (l : List ℕ) (b : ℕ × ℕ × ℕ), (∀ i ∈ l, i < limit) → b.1 ≤ limit →
      (l.foldl (fun (best : ℕ × ℕ × ℕ) i =>
        let d := i + 1
        let n := (Uniform2752InteriorBandTariff.small d).foldl (fun s Jv => s + Jv.2 * possible Jv.1 top *
          (q + 15) ^ Jv.1.length * K.b ^ (d - Jv.1.length)) 0
        let den := (K.b * c) ^ d
        if n * best.2.2 < best.2.1 * den then (d, n, den) else best) b).1 ≤ limit := by
    intro l
    induction l with
    | nil => intro b _ hb; exact hb
    | cons i l ih =>
      intro b hl hb
      rw [List.foldl_cons]
      refine ih _ (fun j hj => hl j (List.mem_cons_of_mem _ hj)) ?_
      dsimp only
      split
      · exact hl i List.mem_cons_self
      · exact hb
  refine gen _ _ (fun i hi => List.mem_range.mp hi) ?_
  exact Nat.zero_le _

theorem smallLen (d : ℕ) (h : d ≤ 4) : (Uniform2752InteriorBandTariff.small d).length ≤ 202 := by
  interval_cases d <;> decide +kernel

/-- List (List ℕ × ℕ) added by `split` with `f` levels of fuel. -/
def splitRoom : ℕ → ℕ
  | 0 => 0
  | f+1 => 5 * splitRoom f + 203

theorem splitLen (K : Consts) (q : ℕ) : ∀ (f : ℕ) (T : List (List ℕ × ℕ)) (Ks : List ℕ) (left w : ℕ),
    (split K q f T Ks left w).length ≤ T.length + splitRoom f
  | 0, T, _, _, _ => by simp [split, splitRoom]
  | f+1, T, Ks, left, w => by
    rw [split]
    split
    · simp [tset, splitRoom]
    split
    · unfold leaf
      have e := tsetFold (Uniform2752InteriorBandTariff.small (choose K q left (Ks.foldl max 0) (4 - Ks.length)))
        (fun Ja => (Ja.1 ++ Ks, min K.weight (Uniform2752InteriorBandValue.cdiv (Ja.2 * K.weight)
          (left ^ choose K q left (Ks.foldl max 0) (4 - Ks.length))))) T
      simp only at e ⊢
      rw [e]
      have := smallLen (choose K q left (Ks.foldl max 0) (4 - Ks.length))
        ((chooseLe K q left (Ks.foldl max 0) (4 - Ks.length)).trans (Nat.sub_le 4 _))
      simp only [splitRoom]
      omega
    · have gen : ∀ (l : List ℕ) (acc : List (List ℕ × ℕ) × Bool),
          (l.foldl (fun (acc : List (List ℕ × ℕ) × Bool) n =>
            if acc.2 then acc
            else (split K q f acc.1 (List.replicate n w ++ Ks) (left - n * w) (w / 2),
              left ≤ n * w)) acc).1.length ≤ acc.1.length + l.length * splitRoom f := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons n l ih =>
          intro acc
          rw [List.foldl_cons]
          refine (ih _).trans ?_
          split
          · simp only [List.length_cons, Nat.succ_mul]; omega
          · have := splitLen K q f acc.1 (List.replicate n w ++ Ks) (left - n * w) (w / 2)
            simp only [List.length_cons, Nat.succ_mul]
            omega
      refine (gen _ (T, false)).trans ?_
      simp only [List.length_range, splitRoom]
      have : 1 + min (W w) (4 - Ks.length) ≤ 5 := by omega
      have := Nat.mul_le_mul_right (splitRoom f) this
      omega

theorem polynomialKeys (K : Consts) (q c : ℕ) :
    (∀ e ∈ polynomial K q c, e ∈ split K q 3 [] [] c 128) ∧
      (polynomial K q c).Pairwise (fun a b => termKey a < termKey b) := by
  refine resolveKeys _ ((splitLen K q 3 [] [] c 128).trans ?_)
  simp [splitRoom]

end Lengths

/-- Entries sharing one key appear at most once in a list with increasing keys. -/
theorem atMostOne {l : List (List ℕ × ℕ)} (pw : l.Pairwise (fun a b => termKey a < termKey b))
    {P : List ℕ × ℕ → Bool} (same : ∀ a ∈ l, ∀ b ∈ l, P a → P b → termKey a = termKey b) :
    (l.filter P).length ≤ 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.pairwise_cons.mp pw
    have ih' := ih hl fun a ha b hb => same a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    by_cases px : P x
    · rw [List.filter_cons_of_pos px]
      have none : l.filter P = [] := by
        refine List.filter_eq_nil_iff.mpr fun a ha pa => ?_
        have := same x List.mem_cons_self a (List.mem_cons_of_mem _ ha) px pa
        exact absurd this (ne_of_lt (hx a ha))
      simp [none]
    · rw [List.filter_cons_of_neg px]
      exact ih'

/-- M4: an early coefficient is bounded by the ordinary coefficient of its shape. -/
theorem earlyUnique (K : Consts) (q left : ℕ) (m : Finset GridKey) :
    earlyCoeff K q left m ≤
      Sieve.Later.coeff K.weight (polynomial K q left) (Sieve.Later.shape id m) := by
  unfold earlyCoeff
  split
  swap
  · exact Sieve.Later.coeff_nonneg _ _ _
  let P := fun e : List ℕ × ℕ =>
    decide (Sieve.Later.Words.represents (Sieve.Later.weight id) m e.1)
  obtain ⟨_, pw⟩ := polynomialKeys K q left
  have one : ((polynomial K q left).filter P).length ≤ 1 := by
    refine atMostOne pw fun a _ b _ pa pb => ?_
    have ra := of_decide_eq_true pa
    have rb := of_decide_eq_true pb
    refine keyPerm (List.perm_iff_count.mpr fun x => ?_)
    rw [ra x, rb x]
  have mem : ∀ e ∈ (polynomial K q left).filter P,
      (e.2 : ℚ) / K.weight ≤
        Sieve.Later.coeff K.weight (polynomial K q left) (Sieve.Later.shape id m) := by
    intro e he
    obtain ⟨hT, pe⟩ := List.mem_filter.mp he
    have rep := of_decide_eq_true pe
    rw [← Sieve.Later.vector_eq id rep]
    exact Sieve.Later.coeff_ge hT _
  change (((polynomial K q left).filter P).map fun e => (e.2 : ℚ) / K.weight).sum ≤ _
  generalize hF : (polynomial K q left).filter P = F at one mem
  match F, one with
  | [], _ => simpa using Sieve.Later.coeff_nonneg _ _ _
  | [e], _ => simpa using mem e List.mem_cons_self

#print axioms mergeSorted
#print axioms msortSorted
#print axioms resolveKeys
#print axioms splitLen
#print axioms polynomialKeys
#print axioms earlyUnique
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint
