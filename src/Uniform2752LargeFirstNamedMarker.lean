import Uniform2752LargeFirstNear
import Uniform2752LargeFirstCost

/-! Disintegrate the small-list continuation by the name assigned
to the large endpoint of the prescribed nonzero tag. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset Contacts Contacts.Sieve.Large Contacts.Sieve.Small
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

theorem choices_total {X I : Type} [Fintype I] (w : X → ℕ)
    (n c : ℕ) (s : Finset X) (pay : I → List X → ℚ) :
    (∑ i, choices w n c s (pay i)) = choices w n c s (fun xs => ∑ i, pay i xs) := by
  induction n generalizing c s pay with
  | zero => rfl
  | succ n ih =>
    simp only [choices]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum]
    exact congrArg (_ * ·) (ih _ _ (fun i xs => pay i (x :: xs)))

theorem tag_index {xs : List Arc} (e : Enumerated xs) (a : Fin 6)
    (ha : nearTag xs = a.val+1) :
    ∃ i : Fin xs.length, (xs.get i).1.val = a.val ∧ (xs.get i).2.val = 2^a.val := by
  have hit : ∃ x ∈ xs.toFinset, Direct.near x := by
    by_contra h
    have z : nearTag xs = 0 := (Profile.zero Direct.near xs.toFinset).mpr h
    omega
  obtain ⟨x,hx,near⟩ := hit
  have mem := List.mem_toFinset.mp hx
  have slot := near_age e mem near
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
  refine ⟨i,?_⟩
  rw [hi]
  have age : x.1.val = a.val := by omega
  exact ⟨age,by rw [← age]; exact near⟩

variable {q : ℕ}

def byMarker (f : FrameOf) (p : Tapes (Fin q)) (t : ℕ)
    (xs : List Arc) (i : Fin xs.length) (l : Fin q) (ys : List Marker) :=
  assignments xs ys (fun r h =>
    f.marker p t (age xs ys r) (coordX xs ys r) h ∧ (r = .inl i → h = l))

theorem marker_total (f : FrameOf) (p : Tapes (Fin q)) (t : ℕ)
    (xs : List Arc) (i : Fin xs.length) (ys : List Marker) :
    (∑ l, byMarker f p t xs i l ys) = markerPrice f p t xs ys := by
  unfold byMarker markerPrice assignments
  by_cases h : xs.length + ys.length ≤ q
  · simp only [if_pos h]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_eq_single (e (.inl i))]
    · have eq : (∀ r, f.marker p t (age xs ys r) (coordX xs ys r) (e r) ∧
          (r = .inl i → e r = e (.inl i))) ↔
          ∀ r, f.marker p t (age xs ys r) (coordX xs ys r) (e r) :=
        ⟨fun h r => (h r).1,fun h r => ⟨h r,congrArg e⟩⟩
      simp only [eq]
    · intro l _ ne
      exact if_neg fun ok => ne ((ok (.inl i)).2 rfl).symm
    · simp
  simp [h]

def namedRoute (f : FrameOf) (p : Tapes (Fin q)) (t : ℕ) (xs : List Arc)
    (n c : ℕ) (i : Fin xs.length) (l : Fin q) :=
  choices (fun x => (part (gaps xs.toFinset) x).card) n c
    (Contacts.Sieve.Small.occupied f p t) (byMarker f p t xs i l)

theorem route_total (f : FrameOf) (p : Tapes (Fin q)) (t : ℕ) (xs : List Arc)
    (n c : ℕ) (i : Fin xs.length) :
    (∑ l, namedRoute f p t xs n c i l) = routePrice f p t xs n c := by
  unfold namedRoute routePrice
  rw [choices_total]
  simp_rw [marker_total]

theorem named_nonneg (f : FrameOf) (p : Tapes (Fin q)) (t : ℕ) (xs : List Arc)
    (n c : ℕ) (i : Fin xs.length) (l : Fin q) :
    0 ≤ namedRoute f p t xs n c i l := by
  apply choices_nonneg
  intro ys
  unfold byMarker assignments
  split
  · exact sum_nonneg fun _ _ => by split <;> norm_num
  exact le_rfl

theorem named_marker (f : FrameOf) (p : Tapes (Fin q)) (t : ℕ) (xs : List Arc)
    (n c : ℕ) (i : Fin xs.length) (l : Fin q)
    (pos : namedRoute f p t xs n c i l ≠ 0) :
    f.marker p t (xs.get i).1.val (xs.get i).2.val l := by
  by_contra bad
  apply pos
  have vanish (ys : List Marker) : byMarker f p t xs i l ys = 0 := by
    unfold byMarker assignments
    split
    · refine sum_eq_zero fun e _ => if_neg fun ok => ?_
      obtain ⟨atI,eq⟩ := ok (.inl i)
      rw [eq rfl] at atI
      exact bad atI
    exact rfl
  unfold namedRoute
  have zero {X : Type} (w : X → ℕ) (a d : ℕ) (s : Finset X) :
      choices w a d s (fun _ => 0) = 0 := by
    induction a generalizing d s with
    | zero => rfl
    | succ a ih => simp [choices,ih]
  rw [show byMarker f p t xs i l = fun _ => 0 from funext vanish]
  exact zero _ _ _ _

#print axioms choices_total
#print axioms tag_index
#print axioms marker_total
#print axioms route_total
#print axioms named_nonneg
#print axioms named_marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
