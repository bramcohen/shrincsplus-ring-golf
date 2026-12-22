import Uniform2754OrderedStartCharge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset Direct Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Start

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open Cover

/-- Below the first feasible depth, the two oriented site intervals miss each other. -/
theorem markDepth {k : Fin 3} {j i n : ℕ} {b : Bucket n} {y : Ticket}
    {x : ℤ} {a : Fin n}
    (mark : (firstFrame k y j).marker (Event.tapes k b) (j+1) i x a) :
    Return.floor k j ≤ i := by
  by_contra! early
  have room := Return.cutoff k (j+i) (by unfold Return.floor at *; omega)
  rw [show j+i+1 = j+1+i by omega,pow_add,←mul_assoc] at room
  have target := Return.rootBound k (b a) (j+1+i)
  rw [pow_add _ (j+1),←mul_assoc] at target
  have child : ((Event.path k (b a)).site (j+1+i)).val < 1024 :=
    target.trans_le room
  have base := Nat.mul_le_mul_right (2^i) (Return.siblingBound k y j)
  have parent := base.trans room
  rw [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul,mul_comm _ (2^i)] at parent
  have bound : size i * (firstFrame k y j).site.val + size i ≤ 1024 := by
    unfold size
    exact_mod_cast parent
  obtain ⟨lo,hi,site⟩ := mark
  change Geometry.same (Geometry.orient (firstFrame k y j).reverse (firstFrame k y j).site.val
    ((Event.path k (b a)).site (j+1+i)).val i) (1024+x) at site
  have pos := size_pos i
  have nn : 0 ≤ size i * (firstFrame k y j).site.val :=
    mul_nonneg (by omega) (by positivity)
  unfold Geometry.same Geometry.orient at site
  split at site <;> omega

theorem trailWidth {H : Type} {D : Band (Mark H)} {d : ℕ}
    (width : ∀ z, D.allowed z → D.right z ≤ D.left z + size (11-d))
    (first : ∀ z, D.allowed z → D.left z ≤ 0 → D.right z < size (11-d))
    {l r : ℤ} {xs : List (Mark H)} (p : D.Trail 0 (size 11) l r xs) :
    size 11 ≤ r + xs.length * size (11-d) ∧
      (r = 0 → size 11 < r + xs.length * size (11-d)) := by
  induction p with
  | done => simp [show size 11 ≠ 0 by decide]
  | @take l r z xs u _ _ ih =>
    have step := width z u.1
    have left : D.left z ≤ r := by simpa using u.2.1
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    constructor
    · linarith only [left,step,ih.1]
    intro e
    have small := first z u.1 (by omega)
    linarith only [small,e,ih.1]

theorem longTrail {k : Fin 3} {j n : ℕ} {b : Bucket n} {y : Ticket}
    {xs : List (Mark (Fin n))}
    (p : Complete (firstFrame k y j) (Event.tapes k b) (j+1) 11 xs) :
    2^(Return.floor k j) < xs.length := by
  let d := Return.floor k j
  have hd : d ≤ 6 := by unfold d Return.floor; omega
  let D := Cover.profile (firstFrame k y j) (Event.tapes k b) (j+1) 11
  have power (z : Mark (Fin n)) (h : D.allowed z) :
      2 * size (11-z.i-1) ≤ size (11-d) := by
    have hi : d ≤ z.i := markDepth h.2
    rw [←size_succ]
    apply size_mono
    have hz : z.i < 11 := h.1
    omega
  have width (z : Mark (Fin n)) (h : D.allowed z) :
      D.right z ≤ D.left z + size (11-d) := by
    change Cover.R 11 z.i z.x ≤ Cover.L 11 z.i z.x + size (11-d)
    unfold Cover.R Cover.L
    refine (min_le_right _ _).trans (le_trans ?_
      (add_le_add_left (le_max_right _ _) _))
    linarith only [power z h]
  have first (z : Mark (Fin n)) (h : D.allowed z) (l : D.left z ≤ 0) :
      D.right z < size (11-d) := by
    change Cover.L 11 z.i z.x ≤ 0 at l
    unfold Cover.L at l
    change Cover.R 11 z.i z.x < _
    unfold Cover.R
    have lo : 0 ≤ z.x := h.2.1
    have e : z.x = 0 := by
      by_contra ne
      have pos := Int.mul_pos (show 0 < 2*z.x-1 by omega)
        (show 0 < size (11-z.i-1) from size_pos _)
      have := (le_max_right _ _).trans l
      omega
    apply lt_of_le_of_lt (min_le_right _ _)
    rw [e, mul_zero,zero_add,one_mul]
    have := power z h
    have := size_pos (11-z.i-1)
    omega
  have more := (trailWidth (d:=d) width first p).2 rfl
  rw [zero_add,show size 11 = size d * size (11-d) from
    (by rw [←size_add,show d+(11-d)=11 by omega])] at more
  have less := lt_of_mul_lt_mul_right more (show 0 ≤ size (11-d) by have := size_pos (11-d); omega)
  change (2:ℤ)^d < _ at less
  exact_mod_cast less

#print axioms longTrail

/-- Charging the first ten sites twice leaves a strict margin even when
two additional marks at depth ten each advance by two sites. -/
private def gauge (r : ℤ) := r + min r 10

private def reachFee {H : Type} (w : ℤ) (z : Mark H) :=
  4 + if z.i ≤ 9 then w-4 else 0

private theorem reachStep {H : Type} {z : Mark H} {d : ℕ} (hd : d ≤ 6)
    (depth : d ≤ z.i) (hi : z.i < 11) {r : ℤ} (left : Cover.L 11 z.i z.x ≤ r) :
    gauge (Cover.R 11 z.i z.x) ≤ gauge r + reachFee (size (11-d)) z := by
  have wide : 32 ≤ size (11-d) := size_mono (show 5 ≤ 11-d by omega)
  have cap : Cover.R 11 z.i z.x ≤ r + 2 * size (11-z.i-1) := by
    unfold Cover.L at left
    apply (min_le_right _ _).trans
    linarith only [(le_max_right _ _).trans left]
  unfold gauge reachFee
  split
  next old =>
    have half : 2 * size (11-z.i-1) ≤ size (11-d) := by
      rw [←size_succ]
      exact size_mono (by omega)
    by_cases late : 10 ≤ r
    · omega
    have lr : 0 ≤ r := (le_max_left _ _).trans left
    by_cases short : size (11-z.i-1) ≤ 10
    · omega
    have le : z.x ≤ 0 := by
      by_contra! pos
      have o := Int.mul_le_mul_of_nonneg_right (show 1 ≤ 2*z.x-1 by omega)
        (show 0 ≤ size (11-z.i-1) by omega)
      rw [one_mul] at o
      unfold Cover.L at left
      have := (le_max_right _ _).trans left
      omega
    have bound : Cover.R 11 z.i z.x ≤ size (11-z.i-1) := by
      apply (min_le_right _ _).trans
      simpa using Int.mul_le_mul_of_nonneg_right (show 2*z.x+1 ≤ 1 by omega)
        (show 0 ≤ size (11-z.i-1) by omega)
    omega
  next deep =>
    rw [show 11-z.i-1 = 0 by omega, show size 0 = 1 by rfl] at cap
    omega

private theorem reachSum {k : Fin 3} {j n : ℕ} {b : Bucket n} {y : Ticket}
    {l r : ℤ} {xs : List (Mark (Fin n))}
    (p : (Cover.profile (firstFrame k y j) (Event.tapes k b) (j+1) 11).Trail
      0 (size 11) l r xs) :
    gauge (size 11) ≤ gauge r + (xs.map (reachFee (size (11-Return.floor k j)))).sum := by
  induction p with
  | done => simp
  | @take l r z xs u _ _ ih =>
    have h := reachStep (z:=z) (show Return.floor k j ≤ 6 by unfold Return.floor; omega)
      (markDepth u.1.2) u.1.1 (show Cover.L 11 z.i z.x ≤ r by simpa only [Cover.profile,add_zero] using u.2.1)
    rw [List.map_cons,List.sum_cons,←add_assoc]
    exact ih.trans (add_le_add_left h _)

private theorem broadCount {k : Fin 3} {j n : ℕ} {b : Bucket n} {y : Ticket}
    {xs : List (Mark (Fin n))}
    (p : Complete (firstFrame k y j) (Event.tapes k b) (j+1) 11 xs) :
    (univ.filter fun i : Fin xs.length => (xs.get i).i ≤ 9).card ≤ n := by
  let key := fun i : Fin xs.length => (xs.get i).key
  refine le_trans ?_ (show (univ : Finset (Fin n)).card ≤ n by simp)
  apply card_le_card_of_injOn key (fun _ _ => mem_univ _)
  intro i hi l hl eq
  have h (a : Fin xs.length) := (Band.Trail.after _ p _ (List.get_mem xs a)).1.2
  have a := h i
  change (xs.get i).key = (xs.get l).key at eq
  rw [eq] at a
  obtain ⟨u,v⟩ := FrameOf.oneMark a (h l) (mem_filter.mp hi).2 (mem_filter.mp hl).2
  apply Band.inject p
  change Cover.R 11 (xs.get i).i (xs.get i).x = Cover.R 11 (xs.get l).i (xs.get l).x
  rw [u,v]

theorem loadFloor {k : Fin 3} {j n : ℕ} {b : Bucket n} {y : Ticket}
    {xs : List (Mark (Fin n))}
    (p : Complete (firstFrame k y j) (Event.tapes k b) (j+1) 11 xs) :
    2^Return.floor k j < n := by
  let d := Return.floor k j
  let w := size (11-d)
  have hd : d ≤ 6 := by unfold d Return.floor; omega
  have big : 32 ≤ w := size_mono (show 5 ≤ 11-d by omega)
  have sum : (xs.map (reachFee w)).sum =
      (xs.length:ℤ)*4 + ((univ.filter fun i : Fin xs.length => (xs.get i).i ≤ 9).card:ℤ)*(w-4) := by
    have eq := List.ofFn_get xs
    conv_lhs => rw [←eq,List.map_ofFn,List.sum_ofFn]
    simp only [Function.comp_apply,reachFee,sum_add_distrib,←sum_filter,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
  have low : 2058 ≤ (xs.map (reachFee w)).sum := by
    have z := reachSum p
    rw [show gauge 0 = 0 by rfl, zero_add,show gauge (size 11) = 2058 by rfl] at z
    exact z
  rw [sum] at low
  have a : (xs.length:ℤ) ≤ (n:ℤ)+2 := by exact_mod_cast atMostLoad p le_rfl
  have c := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (broadCount p))
    (show 0 ≤ w-4 by omega)
  by_contra! le
  have le' : (n:ℤ) ≤ size d := by change (n:ℤ) ≤ (2:ℤ)^d; exact_mod_cast le
  have e := Int.mul_le_mul_of_nonneg_right le' (show 0 ≤ w by omega)
  have eq : size d * w = 2048 := by
    unfold w
    rw [←size_add,show d+(11-d)=11 by omega]
    rfl
  linarith only [low,a,c,e,eq]

#print axioms loadFloor

def tooShort (k : Fin 3) (n j : ℕ) (m : Fin 9) :=
  n ≤ 2^Return.floor k j ∨ (m.val < 8 ∧ m.val+3 ≤ 2^Return.floor k j)

theorem shortZero {k : Fin 3} {n j : ℕ} {m : Fin 9} (hj : j < 26)
    (small : tooShort k n j m) : piece k n j m = 0 := by
  have empty (b : Bucket n) (y : Ticket) :
      ¬ Return.OrbitBill.completeClass j 11 le_rfl m k n b y := by
    intro e
    have len := (Return.OrbitBill.counted k n j 11 le_rfl y b m e).2.1
    have full : Complete (firstFrame k y j) (Event.tapes k b) (j+1) 11
        (selected k n j 11 le_rfl y b) := by
      rw [selected,dif_pos e.1]
      exact (physicalShapes k n j 11 y b e.1 le_rfl).choose_spec.1
    have low := longTrail full
    have high := loadFloor full
    unfold tooShort at small
    omega
  have eq (u : ℕ) (hu : u ≤ 11) (same : u = 11) :
      Return.OrbitBill.completeClass j u hu m =
        Return.OrbitBill.completeClass j 11 le_rfl m := by subst u; rfl
  rw [piece,eq (span j) (span_le j) (min_eq_left (by omega : 11 ≤ 45-j))]
  simp [occurrenceCost,Masks.ind,empty,avgConst]

#print axioms shortZero

def remaining (b : Ticks) :=
  ∀ k n, Active k n → ∀ j, j < 26 → ∀ m, ¬tooShort k n j m →
    commonPrice k n * piece k n j m ≤ (b k n j m : ℚ) / 2^20

theorem ofRemaining {b : Ticks} (h : remaining b) : covers b := by
  intro k n a j hj m _
  by_cases small : tooShort k n j m
  · rw [shortZero hj small,mul_zero]
    positivity
  exact h k n a j hj m small

theorem fromRemaining (h : remaining _root_.Uniform2754.PriceBridge.Deep.Start.ticks) :
    StartBound startAllowance piece :=
  fromCells (ofRemaining h)

#print axioms fromRemaining

end Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
