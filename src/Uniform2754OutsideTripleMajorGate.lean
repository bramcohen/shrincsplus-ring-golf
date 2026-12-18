import Uniform2754OutsideTripleMajorOther
import Uniform2754OutsideTripleMajorGrid
import Uniform2754OutsideTripleCalendar
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Major
open Contacts Batch Cover _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 19000

private theorem strict {n m : ℕ} {v : Fin m → Fin n} (inj : Function.Injective v)
    {a : Fin n} (away : ∀ b, v b ≠ a) : m < n := by
  have h : ¬ Function.Surjective v := by
    intro all
    obtain ⟨b,h⟩ := all a
    exact away b h
  simpa using Fintype.card_lt_of_injective_not_surjective v inj h

variable {n j : ℕ} {k : Fin 3} {a : Bucket n} {r : Ticket}

theorem strictShape {m : ℕ} (h : shape j m k n a r) (small : m ≤ 10)
    (hj : j ≤ 37) (hi : n ≤ 28) : m < n := by
  obtain ⟨e,xs,t,rfl⟩ := h
  obtain ⟨v,ev⟩ := extra (level:=8) e.1 hi hj (by decide) (Or.inr le_rfl)
  refine strict (Cover.distinct t le_rfl (by omega)) (a:=v) ?_
  intro b eq
  have mark := (Band.Trail.after _ t _ (List.get_mem xs b)).1.2
  have l := levels t le_rfl _ (List.get_mem xs b)
  change (xs.get b).key = v at eq
  rw [←eq] at ev
  exact ev _ (by omega) _ mark

theorem shapeZero {m : ℕ} (hm : m ≤ 10) (hj : j ≤ 37) (hn : n ≤ m) :
    occurrenceCost (shape j m) k n = 0 := by
  have no (a : Bucket n) (r : Ticket) : ¬shape j m k n a r :=
    fun h => (not_lt.mpr hn) (strictShape h hm hj (by omega))
  simp [occurrenceCost,Masks.ind,no,avgConst]

theorem tripleZero (j : Fin 44) (k : Fin 3) : physicalThree j k 2 = 0 ∧ ordered j k 2 = 0 := by
  by_cases h : inRange j
  · have hj : j.val ≤ 37 := h.2.trans (by decide)
    have no (v : Names 3) (a : Bucket 3) (r : Ticket) : ¬pins j.val k a r v :=
      fun e => (lt_irrefl 3) (strictShape (pins_shape e) (by decide) hj (by decide))
    change (if 3 ≤ 2 then 0 else if inRange j then occurrenceCost (shape j.val 3) k 3 else 0) = 0 ∧
      (if h : 3 ≤ 3 then if inRange j then ((3:ℕ).descFactorial 3:ℚ) *
        ∑ s : Fin 3, pinCost j.val k (s,firstThree h) else 0 else 0) = 0
    simp [h,shapeZero (by decide : 3 ≤ 10) hj (le_refl 3),pinCost,no,Masks.ind,avgConst]
  simp [physicalThree,ordered,h]

private theorem priceCheck : ∀ q : Fin 18, ∀ j : Fin 6,
    Wave.window q.val (cap q.val) (46-(j.val+1+10)) 32 < 32 := by decide +kernel

theorem strictGrid {m age : ℕ} (g : Grid age 10 32 m)
    (d : deepAt j k n a r) (hi : n ≤ 17) (early : k.val+j ≤ 5)
    (origin : k.val+j+age ≤ 6) : m < n := by
  have p := priceCheck ⟨n,by omega⟩ ⟨j,by omega⟩
  have marks (b : Fin m) :
      ∃ (v : Fin n) (i : ℕ) (x : ℤ), age ≤ i ∧ i < 10 ∧
        (firstFrame k r j).marker (Event.tapes k a) (j+1) i x v ∧
        touches 10 32 (g.start b) i x := by
    obtain ⟨v,i,x,z,ih,hz,hu,mk,cv⟩ := windowHit d (by omega) (h:=10)
      (by omega) p (by decide) _ (g.range b).1 (g.range b).2
    have e := originAge mk
    exact ⟨v,i,x,by omega,ih,mk,cv.1.trans_lt hu,hz.trans_lt cv.2⟩
  choose v i x L U A T using marks
  obtain ⟨w,ew⟩ := extra (level:=9) d (by omega) (by omega) le_rfl (Or.inl early)
  refine strict (v:=v) (a:=w) ?_ ?_
  · intro b c e
    have q := A b
    rw [e] at q
    obtain ⟨eq,r⟩ := FrameOf.oneMark q (A c) (Nat.le_of_succ_le_succ (U b)) (Nat.le_of_succ_le_succ (U c))
    have t := T b
    rw [eq,r] at t
    exact g.disjoint _ _ (L c) (U c) b c t (T c)
  · intro b e
    rw [←e] at ew
    exact ew _ (Nat.le_of_succ_le_succ (U b)) _ (A b)

private def grid2 : Grid 1 10 32 3 where
  start b := 496*b.val
  range b := by change 0 ≤ _ ∧ _ ≤ 1024; omega
  disjoint i x u v b c r s := by
    apply Fin.ext
    fin_cases b <;> fin_cases c <;> interval_cases i <;> norm_num [touches,size] at r s ⊢ <;> omega
  boundary _ _ _ _ e := by omega

def threshold (k j : ℕ) : ℕ :=
  match k+j with
  | 0 | 1 => 29
  | 2 => 18
  | 3 => 10
  | 4 => 6
  | 5 => 4
  | _ => 3

theorem necessary (d : deepAt j k n a r) (hi : n ≤ 28) : threshold k.val j ≤ n := by
  have prev := loadFloor d hi
  have lo := needTriple k a r d
  by_cases late : 6 ≤ k.val+j
  · obtain ⟨x,e⟩ := Nat.exists_eq_add_of_le late
    unfold threshold
    rw [e,Nat.add_comm 6]
    exact lo
  unfold threshold
  unfold minLoad at prev
  generalize he : k.val+j = u at prev ⊢
  have hu : u ≤ 5 := by omega
  interval_cases u
  · exact prev
  · change 28 ≤ n at prev
    have p : Wave.window n (cap n) (46-(j+1+11)) 37 < 37 := by
      rw [show n=28 by omega]
      have hj : j ≤ 1 := by omega
      interval_cases j <;> decide +kernel
    have := count d hi (by omega) (by decide) p (by decide) early (by omega)
    omega
  · change 18 ≤ n
    by_contra h
    have := strictGrid grid16 d (by omega) (by omega) (by omega)
    omega
  · change 10 ≤ n
    by_contra h
    have := strictGrid grid8 d (by omega) (by omega) (by omega)
    omega
  · change 6 ≤ n
    by_contra h
    have := strictGrid grid4 d (by omega) (by omega) (by omega)
    omega
  · change 4 ≤ n
    by_contra h
    have := strictGrid grid2 d (by omega) (by omega) (by omega)
    omega

theorem zero (h : n < threshold k.val j) : occurrenceCost (deepAt j) k n = 0 := by
  have hi : n ≤ 28 := by unfold threshold at h; split at h <;> omega
  have no (a : Bucket n) (r : Ticket) : ¬deepAt j k n a r :=
    fun d => (not_le.mpr h) (necessary d hi)
  simp [occurrenceCost,Masks.ind,no,avgConst]

#print axioms tripleZero
#print axioms shapeZero
#print axioms zero
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Major
