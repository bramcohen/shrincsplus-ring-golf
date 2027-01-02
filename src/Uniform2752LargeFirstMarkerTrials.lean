import Uniform2752LargeFirstNamedMarker
import Uniform2752InteriorBandOrdered

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset Contacts Contacts.Sieve.Large Contacts.Sieve.Small
open scoped Classical
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 900000
set_option maxRecDepth 12000

section
theorem choices_zero_pay {X : Type} (w : X → ℕ) (n c : ℕ) (s : Finset X) :
    choices w n c s (fun _ => 0) = 0 := by
  induction n generalizing c s with
  | zero => rfl
  | succ n ih => simp [choices,ih]

theorem choices_extend {X : Type} (w : X → ℕ) (n c : ℕ) (s u : Finset X)
    (pay : List X → ℚ) (sub : s ⊆ u)
    (live : ∀ xs, pay xs ≠ 0 → ∀ x ∈ xs, x ∈ u → x ∈ s) :
    choices w n c s pay = choices w n c u pay := by
  let _ : DecidableEq X := Classical.typeDecidableEq X
  induction n generalizing c s u pay with
  | zero => rfl
  | succ n ih =>
    rw [choices,choices]
    refine Eq.trans ?_ (sum_subset sub ?_)
    · refine sum_congr rfl fun x _ => congrArg (_ * ·) (ih _ _ _ _ ?_ ?_)
      · intro y hy
        exact mem_erase.mpr ⟨(mem_erase.mp hy).1,sub (mem_erase.mp hy).2⟩
      intro ys pos y hy hmem
      exact mem_erase.mpr ⟨(mem_erase.mp hmem).1,
        live (x::ys) pos y (List.mem_cons_of_mem _ hy) (mem_erase.mp hmem).2⟩
    intro x hx bad
    have hz : (fun ys => pay (x::ys)) = fun _ => 0 := by
      funext ys
      by_contra h
      exact bad (live (x::ys) h x (List.mem_cons_self) hx)
    rw [hz,choices_zero_pay,mul_zero]

theorem choices_scale {X : Type} (w : X → ℕ) (n c : ℕ) (s : Finset X)
    (pay : List X → ℚ) (a : ℚ) :
    a * choices w n c s pay = choices w n c s (fun xs => a * pay xs) := by
  induction n generalizing c s pay with
  | zero => rfl
  | succ n ih =>
    rw [choices,choices,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_left_comm a,ih]

theorem choices_average {X I : Type} [Fintype I] (w : X → ℕ) (n c : ℕ)
    (s : Finset X) (pay : I → List X → ℚ) (a : I → ℚ) :
    (∑ i, a i * choices w n c s (pay i)) =
      choices w n c s (fun xs => ∑ i, a i * pay i xs) := by
  simp_rw [choices_scale]
  exact choices_total w n c s (fun i xs => a i * pay i xs)

variable {q : ℕ} (f : FrameOf) (p : Tapes (Fin q)) (t : ℕ) (xs : List Arc)

theorem small_witness (ys : List Marker) (e : Pick xs ys ↪ Fin q)
    (ok : ∀ j, f.marker p t (age xs ys j) (coordX xs ys j) (e j)) :
    ∀ x ∈ ys, x ∈ Contacts.Sieve.Small.occupied f p t := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  simp only [Contacts.Sieve.Small.occupied,mem_filter,mem_univ,true_and]
  exact ⟨e (.inr i),ok (.inr i)⟩

theorem route_univ (n c : ℕ) :
    routePrice f p t xs n c =
      choices (fun x => (part (gaps xs.toFinset) x).card) n c univ (markerPrice f p t xs) := by
  apply choices_extend _ _ _ _ _ _ (subset_univ _)
  intro ys pos x hx _
  by_contra bad
  apply pos
  unfold markerPrice assignments
  split
  · exact sum_eq_zero fun e _ => if_neg fun h => bad (small_witness f p t xs ys e h x hx)
  rfl

theorem named_univ (n c : ℕ) (i : Fin xs.length) (l : Fin q) :
    namedRoute f p t xs n c i l =
      choices (fun x => (part (gaps xs.toFinset) x).card) n c univ (byMarker f p t xs i l) := by
  apply choices_extend _ _ _ _ _ _ (subset_univ _)
  intro ys pos x hx _
  by_contra bad
  apply pos
  unfold byMarker assignments
  split
  · exact sum_eq_zero fun e _ => if_neg fun h =>
      bad (small_witness f p t xs ys e (fun j => (h j).1) x hx)
  rfl
end

section
def listFee (G : Finset ℤ) (c : ℕ) {n : ℕ} (a : Fin n → Marker) : ℚ :=
  ∏ i, (Contacts.Sieve.Small.weight G (a i)) / ((c - 8*i.val : ℕ) : ℚ)

theorem list_cons (G : Finset ℤ) (c : ℕ) {n : ℕ} (x : Marker) (a : Fin n → Marker) :
    listFee G c (Fin.cons x a : Fin (n+1) → Marker) =
      ((part G x).card : ℚ) / c * listFee G (c-8) a := by
  unfold listFee
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,mul_zero,Nat.sub_zero,Fin.val_succ,
    Nat.sub_sub,Contacts.Sieve.Small.weight]
  apply congrArg
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.mul_succ,Nat.add_comm (8 * i.val)]

theorem choices_ordered (G : Finset ℤ) (n c : ℕ) (S : Finset Marker)
    (pay : List Marker → ℚ) :
    choices (fun x => (part G x).card) n c S pay =
      ∑ a ∈ ordered n S, listFee G c a * pay (List.ofFn a) := by
  induction n generalizing c S pay with
  | zero => simp [choices,Contacts.Sieve.Small.ordered,listFee]
  | succ n ih =>
    rw [choices,Contacts.Sieve.Small.ordered,sum_biUnion]
    · refine sum_congr rfl fun x _ => ?_
      rw [sum_image]
      · have eq : @Finset.erase Marker (Classical.typeDecidableEq Marker) S x =
            S.erase x := by congr; exact Subsingleton.elim _ _
        rw [eq,ih,mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [list_cons,mul_assoc,List.ofFn_succ]
        simp
      intro a _ b _ e
      funext i
      simpa using congrFun e i.succ
    intro x _ y _ ne
    refine disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,_,e⟩ := mem_image.mp hb
    exact ne (by simpa using congrFun e.symm 0)

theorem choices_interior (G : Finset ℤ) (n c : ℕ) (pay : List Marker → ℚ) :
    choices (fun x => (part G x).card) n c univ pay =
      ∑ a ∈ Contacts.Sieve.Small.supported n univ, listFee G c a * pay (List.ofFn a) := by
  rw [choices_ordered]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro a ha absent
  obtain ⟨i,hi⟩ := not_forall.mp (fun h => absent (mem_filter.mpr ⟨ha,h⟩))
  refine mul_eq_zero_of_left (prod_eq_zero (mem_univ i) ?_) _
  simp [Contacts.Sieve.Small.weight,part,hi]
end

variable {q : ℕ} (f : FrameOf) (p : Tapes (Fin q)) (t : ℕ) (xs : List Arc)

def markerTrials (n c : ℕ) (keep : Fin xs.length → Fin q → Prop) : ℚ :=
  let G := gaps xs.toFinset
  ∑ a ∈ Contacts.Sieve.Small.supported n univ,
    let ys := List.ofFn a
    listFee G c a * ∑ e : Pick xs ys ↪ Fin q,
      if (∀ j, f.marker p t (age xs ys j) (coordX xs ys j) (e j)) ∧
          (∀ j, keep j (e (.inl j))) then (1 : ℚ) else 0

theorem assignments_full (ys : List Marker) (ok : Pick xs ys → Fin q → Prop) :
    assignments xs ys ok =
      ∑ e : Pick xs ys ↪ Fin q, if ∀ i, ok i (e i) then (1:ℚ) else 0 := by
  unfold assignments
  split
  · rfl
  next h =>
    symm
    exact sum_eq_zero fun e _ => (h (pick_size e)).elim

theorem marker_ite {P Q : Prop} (a : Decidable P) (b : Decidable Q) (e : P ↔ Q) :
    @ite ℚ P a 1 0 = @ite ℚ Q b 1 0 := by
  cases propext e
  rw [Subsingleton.elim a b]

theorem route_trials (n c : ℕ) :
    routePrice f p t xs n c = markerTrials f p t xs n c (fun _ _ => True) := by
  rw [route_univ,choices_interior]
  unfold markerTrials
  refine sum_congr rfl fun a _ => congrArg (_ * ·) ?_
  unfold markerPrice
  rw [assignments_full]
  refine sum_congr rfl fun e _ => ?_
  refine marker_ite _ _ ?_
  exact (and_iff_left (fun _ => trivial)).symm

theorem named_trials (n c : ℕ) (i : Fin xs.length) (l : Fin q) :
    namedRoute f p t xs n c i l =
      markerTrials f p t xs n c (fun j y => j = i → y = l) := by
  rw [named_univ,choices_interior]
  unfold markerTrials
  refine sum_congr rfl fun a _ => congrArg (_ * ·) ?_
  unfold byMarker
  rw [assignments_full]
  refine sum_congr rfl fun e _ => ?_
  refine marker_ite _ _ ?_
  constructor
  · intro h
    exact ⟨fun j => (h j).1,fun j hj => (h (.inl j)).2 (congrArg Sum.inl hj)⟩
  rintro ⟨marks,tag⟩ j
  exact ⟨marks j,fun h => (congrArg e h).trans (tag i rfl)⟩

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
