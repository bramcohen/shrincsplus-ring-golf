import Uniform2754OrderedGapRoutePool
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


variable {α : Type}

def rowInputs (n : ℕ) (B : Finset α) (U : α → Paired.Window) (r : α → ℕ) (q : Paired.Window) :=
  B.filter (fun j => route n (U j) (r j) = q)

def rowWidth (w : Paired.Window) (r : ℕ) := 4*(w.k+r+1)

structure Routing (n : ℕ) (B : Finset α) (U : α → Paired.Window) (X r : α → ℕ)
    (T : Finset Paired.Window) (t : Paired.Window → ℕ → ℕ) : Prop where
  pop : ∀ j ∈ B, (U j).k+r j ≤ n
  fit : ∀ j ∈ B, ∀ d < rowWidth (U j) (r j), _root_.Uniform2754.Small.Packed.limb
    _root_.Uniform2754.Small.Packed.Columns.base (X j) (Book.offset (U j).k (r j)+d) < 2^232
  absent : ∀ j ∈ B, route n (U j) (r j) ∉ T →
    strip (X j) (Book.offset (U j).k (r j)) (rowWidth (U j) (r j)) = 0
  count : ∀ q ∈ T, (rowInputs n B U r q).card ≤ 2^18
  small : ∀ q ∈ T, ∀ d < 4*(q.x+1), t q d ≤ 2^104
  check : ∀ q ∈ T, checkRow q (t q) (rowInputs n B U r q) U X r

theorem no_entry {r X : ℕ} (F : Prices)
    (empty : strip X (Book.offset w.k r) (rowWidth w r) = 0) :
    entry n w X r F = 0 := by
  unfold entry
  refine sum_eq_zero fun z _ => sum_eq_zero fun d _ => ?_
  have v : amount w.k X r z d = 0 := by
    unfold amount
    split
    · rename_i h
      have ht : slot z d < rowWidth w r := slot_lt z h
      rw [strip_eq,Radix.encode] at empty
      have e := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp empty
        (slot z d) (mem_range.mpr ht)
      have pos : 0 < _root_.Uniform2754.Small.Packed.Columns.base ^ slot z d :=
        pow_pos (by decide +kernel) _
      rw [show Book.port w.k r d z.1 z.2 = Book.offset w.k r + slot z d by
        simp [Book.port,slot,add_assoc]]
      exact (Nat.mul_eq_zero.mp e).resolve_right pos.ne'
    rfl
  simp [v,Directed.bill]

theorem Routing.bound {B : Finset α} {U : α → Paired.Window} {X r : α → ℕ}
    {T : Finset Paired.Window} {t : Paired.Window → ℕ → ℕ}
    (h : Routing n B U X r T t) (F : Prices) (nn : ∀ i w, 0 ≤ F i w) :
    (∑ j ∈ B, entry n (U j) (X j) (r j) F) ≤ ∑ q ∈ T, arrival q (t q) F := by
  let D := fun j => route n (U j) (r j)
  let B' := B.filter fun j => D j ∈ T
  have dest : ∀ j ∈ B', D j ∈ T := fun _ hj => (mem_filter.mp hj).2
  have e : (∑ j ∈ B', entry n (U j) (X j) (r j) F) =
      ∑ j ∈ B, entry n (U j) (X j) (r j) F := by
    apply sum_subset (filter_subset ..)
    intro j hj hn
    exact no_entry F (h.absent j hj (fun v => hn (mem_filter.mpr ⟨hj,v⟩)))
  rw [←e,←sum_fiberwise_of_maps_to dest]
  refine sum_le_sum fun q hq => ?_
  have eq : B'.filter (fun j => D j=q) = rowInputs n B U r q := by
    ext j
    change _ ↔ j ∈ B.filter (fun a => D a=q)
    simp only [B',mem_filter]
    grind
  rw [eq]
  have hit : ∀ j ∈ rowInputs n B U r q, route n (U j) (r j) = q :=
    fun _ hj => (mem_filter.mp hj).2
  refine route_le q (t q) _ U X r hit (fun j hj => h.pop j (mem_filter.mp hj).1)
    (h.count q hq) ?_ (h.small q hq) (h.check q hq) F nn
  intro j hj d hd
  apply h.fit j (mem_filter.mp hj).1 d
  rw [←hit j hj] at hd
  simpa only [route,Single.scatter,Nat.sub_zero,rowWidth] using hd

#print axioms Routing.bound

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
