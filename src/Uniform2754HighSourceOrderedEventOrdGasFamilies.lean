import Uniform2754HighSourceOrderedEventOrdGasInduction
import Uniform2754HighSourceOrderedEventOrdGasSplit

/-! Restrict the histories in the late sum to the half-open interval
[10, 10+n). On this interval their projection is injective. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
namespace RunChain
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

abbrev Family (N : ℕ) := Fin (N+1) → Slice
variable {N : ℕ}

def readDay (Q : Family N) (t : ℕ) : Slice := if h : t < N+1 then Q ⟨t,h⟩ else ∅

theorem readDay_fin (Q : Family N) (i : Fin (N+1)) : readDay Q i.val = Q i := by
  simp [readDay,i.isLt]

def late (roots : ℕ → Slice) (N : ℕ) : Finset (Family N) :=
  ((univ.erase (fun _ => ∅)).filter
    (fun Q => Q 0 = ordNodes (roots 0) ∅ ∧ PairedQ roots 0 Q)).filter LateQ

def middle (roots : ℕ → Slice) (N n : ℕ) := (late roots N).filter (TailEmpty (10+n))

theorem support {roots : ℕ → Slice} {n : ℕ} {Q : Family N}
    (h : Q ∈ insert (fun _ => ∅) (middle roots N n)) :
    LateQ Q ∧ TailEmpty (10+n) Q := by
  rcases mem_insert.mp h with rfl|h
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · exact ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩

theorem separate (roots : ℕ → Slice) (N n : ℕ) :
    Schedule.Separate readDay (insert (fun _ => ∅) (middle roots N n)) n 9 := by
  intro Q hQ T hT he
  funext i
  by_cases h : i.val ≤ 9
  · rw [(support hQ).1 i h,(support hT).1 i h]
  by_cases ht : 10+n ≤ i.val
  · rw [(support hQ).2 i ht,(support hT).2 i ht]
  simpa only [readDay_fin] using he i.val (by omega) (by omega)

theorem middle_le (D : Schedule) (roots : ℕ → Slice) (N n : ℕ)
    (hk : 1 ≤ D.kap (9+n)) (hsteps : ∀ i, 9 < i → i < 9+n → D.Step i) :
    ∑ Q ∈ middle roots N n, D.mass (readDay Q) n 9 ∅ ≤ D.normalizer n 9 - 1 := by
  refine D.nonempty_le readDay n 9 _ (fun _ => ∅) ?_ ?_ (separate roots N n) hk hsteps
  · funext t
    simp [readDay]
  · intro h
    exact (mem_erase.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1).1 rfl

theorem pins_interval {Q : Family N} {n : ℕ} (hl : LateQ Q) (ht : TailEmpty (10+n) Q) :
    pinsOf 0 Q = (range n).biUnion fun i => (readDay Q (10+i)).image fun x => (10+i,x) := by
  ext p
  rw [mem_pinsOf,mem_biUnion]
  constructor
  · rintro ⟨i,x,hx,rfl⟩
    have hlo : ¬ i.val ≤ 9 := by intro h; rw [hl i h] at hx; contradiction
    have hhi : ¬ 10+n ≤ i.val := by intro h; rw [ht i h] at hx; contradiction
    refine ⟨i.val-10,mem_range.mpr (by omega),mem_image.mpr ⟨x,?_,?_⟩⟩
    · rwa [show 10+(i.val-10) = i.val by omega, readDay_fin]
    · simp only [Prod.mk.injEq]; exact ⟨by omega,trivial⟩
  · rintro ⟨j,_,hj⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    unfold readDay at hx
    split at hx
    · rename_i h
      exact ⟨⟨10+j,h⟩,x,hx,by simp⟩
    · contradiction

theorem prod_pins {Q : Family N} {n : ℕ} (hl : LateQ Q) (ht : TailEmpty (10+n) Q)
    (v : Pin → ℝ) :
    ∏ p ∈ pinsOf 0 Q, v p = ∏ i ∈ range n, ∏ x ∈ readDay Q (10+i), v (10+i,x) := by
  rw [pins_interval hl ht, prod_biUnion]
  · apply prod_congr rfl
    intro i _
    exact prod_image (fun x _ y _ e => congrArg Prod.snd e)
  · intro i _ j _ h
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    obtain ⟨y,_,e⟩ := mem_image.mp hp'
    exact h (Nat.add_left_cancel (Prod.mk.inj e).1.symm)

theorem mass_prod (D : Schedule) (path : ℕ → Slice) (n s : ℕ) :
    D.mass path n s (path s) =
      ∏ i ∈ range n, D.edge (s+1+i) (path (s+i)) (path (s+1+i)) := by
  induction n generalizing s with
  | zero => simp [Schedule.mass]
  | succ n ih =>
    rw [Schedule.mass, ih, prod_range_succ', mul_comm]
    simp only [Nat.add_zero, Nat.add_left_comm, Nat.add_comm]

theorem prod_le_mass (D : Schedule) {Q : Family N} {n : ℕ}
    (hl : LateQ Q) (ht : TailEmpty (10+n) Q) (v : Pin → ℝ) (hv : ∀ p, 0 ≤ v p)
    (hd : ∀ i < n, ∏ x ∈ readDay Q (10+i), v (10+i,x) ≤
      D.edge (10+i) (readDay Q (9+i)) (readDay Q (10+i))) :
    ∏ p ∈ pinsOf 0 Q, v p ≤ D.mass (readDay Q) n 9 ∅ := by
  have he : readDay Q 9 = ∅ := by
    unfold readDay
    split
    · exact hl _ (by simp)
    · rfl
  rw [prod_pins hl ht, ← he, mass_prod]
  exact prod_le_prod (fun _ _ => prod_nonneg fun _ _ => hv _) (fun i hi => hd i (mem_range.mp hi))

#print axioms middle_le
#print axioms prod_le_mass
end
end RunChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
