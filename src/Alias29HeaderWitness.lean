import Mathlib.Algebra.BigOperators.Fin
import Alias29HeaderLow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace Alias29.Header
open Finset
section
variable {q : ℕ} {s : Stream q}
attribute [local irreducible] alive lost hit
def shift (L : Finset ℕ) := L.image (· + 1)
def runs (L : Finset ℕ) := L \ shift L
def inside (L : Finset ℕ) := L ∩ shift L
def fringe (L : Finset ℕ) := runs L ∪ (shift L \ L)

theorem shift_card (L : Finset ℕ) : (shift L).card = L.card :=
  card_image_of_injective L (fun _ _ h => Nat.add_right_cancel h)

theorem shift_mem {L : Finset ℕ} {i : ℕ} :
    i ∈ shift L ↔ i ≠ 0 ∧ i-1 ∈ L := by
  rw [shift,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simp [hx]
  · rintro ⟨h,hx⟩
    exact ⟨_,hx,by omega⟩

theorem run_mem {L : Finset ℕ} {i : ℕ} :
    i ∈ runs L ↔ i ∈ L ∧ (i=0 ∨ i-1 ∉ L) := by
  rw [runs,mem_sdiff,shift_mem]
  by_cases h : i = 0 <;> simp [h]

theorem inside_card (L : Finset ℕ) :
    (inside L).card + (runs L).card = L.card := by
  rw [inside,runs,Nat.add_comm,card_sdiff_add_card_inter]

theorem fringe_card (L : Finset ℕ) :
    (fringe L).card = 2*(runs L).card := by
  have hs := shift_card L
  have hi := inside_card L
  have ht := card_sdiff_add_card_inter (shift L) L
  rw [inter_comm] at ht
  unfold inside at hi
  have hd : Disjoint (runs L) (shift L \ L) := by
    exact disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 (run_mem.mp h).1)
  rw [fringe,card_union_of_disjoint hd]
  omega

theorem split_runs (L : Finset ℕ) : runs (children L) = (runs L).image (2*·) := by
  ext i
  rw [run_mem,children_mem,children_mem,mem_image]
  constructor
  · rintro ⟨h,h'⟩
    have he : 2*(i/2) = i := by
      by_contra hn
      have e : (i-1)/2 = i/2 := by omega
      exact (h'.resolve_left (by omega)) (e.symm ▸ h)
    refine ⟨_,run_mem.mpr ⟨h,?_⟩,he⟩
    rw [show i/2-1=(i-1)/2 by omega]
    exact h'.imp_left (by omega)
  · rintro ⟨x,hx,rfl⟩
    rw [show 2*x/2=x by omega, show (2*x-1)/2=x-1 by omega]
    simpa using run_mem.mp hx

def expandAt (L : Finset ℕ) : ℕ → Finset ℕ
  | 0 => L
  | n+1 => children (expandAt L n)

theorem expansion (L : Finset ℕ) (n : ℕ) :
    (expandAt L n).card = L.card * 2^n ∧
    (runs (expandAt L n)).card = (runs L).card := by
  induction n with
  | zero => simp [expandAt]
  | succ n ih =>
    rw [expandAt, children_card, split_runs, card_image_of_injective _ (fun _ _ h => by omega),
      ih.1, ih.2, Nat.pow_succ,Nat.mul_comm 2, Nat.mul_assoc]
    exact ⟨rfl,rfl⟩

theorem covers (s : Stream q) (j n : ℕ) :
    alive s (j+n) ⊆ expandAt (alive s j) n := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    intro y hy
    rw [expandAt,children_mem]
    exact ih ((step s).mp hy).1

theorem pattern_runs {U : ℕ} (hr : Rooted s U) (hu : U ≤ 64) :
    (runs (alive s 5)).card = ∑ i ∈ range 17, startRun (hot s) i := by
  let f := fun i => hot s ((i+1)/2)
  have eq : runs (alive s 5) = (range 32).filter (fun i => f i = 0 ∧ (i = 0 ∨ f (i-1) = 1)) := by
    ext i
    rw [run_mem, pattern s hr hu, pattern s hr hu, mem_filter, mem_range]
    change (i < 32 ∧ f i = 0) ∧ (i = 0 ∨ ¬(i-1 < 32 ∧ f (i-1) = 0)) ↔ _
    have : f (i-1) = 0 ∨ f (i-1) = 1 := by unfold f hot; split <;> simp
    omega
  rw [eq, ← runs32]
  have h (L : Finset ℕ) : L.card = ∑ _i ∈ L, (1:ℕ) := by simp
  rw [h, sum_filter]
  rfl

theorem key_counts (L : Finset ℕ) (n : ℕ) :
    (inside (expandAt L n)).card = L.card*2^n - (runs L).card ∧
    (fringe (expandAt L n)).card = 2*(runs L).card := by
  have e := expansion L n
  have h := inside_card (expandAt L n)
  rw [fringe_card]
  omega

def marked (s : Stream q) (j : ℕ) (L : Finset ℕ) :=
  L.filter (fun i => key s j i ∈ s.V j)

theorem marked_total (s : Stream q) (j : ℕ) (L : Finset ℕ) :
    (marked s j L).card + (marked s j (shift L)).card =
    2*(marked s j (inside L)).card + (marked s j (fringe L)).card := by
  have h : marked s j (fringe L) =
      (marked s j L \ marked s j (shift L)) ∪ (marked s j (shift L) \ marked s j L) := by
    ext
    simp only [marked, fringe, runs, mem_filter, mem_union, mem_sdiff]
    tauto
  have e : marked s j (inside L) = marked s j L ∩ marked s j (shift L) := by
    ext
    simp only [marked, inside, mem_inter, mem_filter]
    tauto
  have dis : ∀ x y : Finset ℕ, Disjoint (x \ y) (y \ x) :=
    fun _ _ => disjoint_left.mpr (fun _ m n => (mem_sdiff.mp m).2 (mem_sdiff.mp n).1)
  rw [h,e,card_union_of_disjoint (dis _ _)]
  have p := card_sdiff_add_card_inter (marked s j L) (marked s j (shift L))
  have r := card_sdiff_add_card_inter (marked s j (shift L)) (marked s j L)
  rw [inter_comm] at r
  omega

theorem marked_bound (s : Stream q) (j : ℕ) (L : Finset ℕ)
    (hl : alive s j ⊆ L) (hj : j ≤ 10) :
    (lost s j).card ≤ 2*(marked s j (inside L)).card + (marked s j (fringe L)).card := by
  rw [← marked_total]
  let A := (marked s j L).image (fun x => 2*x)
  let B := (marked s j (shift L)).image (fun x => 2*x-1)
  have h : lost s j ⊆ A ∪ B := by
    intro y hy
    unfold lost at hy
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hy
    have hy' := children_mem.mp h1
    have hcut : cut s j y := by
      by_contra hn
      exact h2 ((step s).mpr ⟨hy',hn⟩)
    unfold cut at hcut
    rw [if_pos (by omega)] at hcut
    apply mem_union.mpr
    by_cases e : (y+1)/2=y/2
    · left
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨e.symm ▸ hl hy', hcut⟩,by omega⟩
    · right
      have hh : (y+1)/2 ∈ shift L := mem_image.mpr ⟨_,hl hy',by omega⟩
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hh,hcut⟩,by omega⟩
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

end

section
section
variable {q : ℕ} {s : Stream q}
attribute [local irreducible] alive hit

/-- Occupying a depth-4 interior key also excludes every depth-10 key. -/
theorem exclude10 (t : Tracks s) {i : Fin q} {c : ℕ} (hc : 0 < c) (hc' : c < 16)
    (he : key s 4 c = (t.p i 4).val) : i ∉ hit t 10 := by
  open Short2755.Primary.RootGame.Alias29.Geometry in
    have h := hitReach t (n:=6) he
    intro h10
    obtain ⟨b,hb,e⟩ := (hit_iff t 10 i).mp h10
    obtain ⟨z,low,high,es⟩ := lift (n:=5) h
    change 2*32*(c:ℤ)-32 ≤ z at low
    change z < 2*32*(c:ℤ)+32 at high
    exact altExclusion (a:=0) (b:=1024) es (by omega) (by omega)
      ⟨b,by omega,by omega,relative t e⟩

def pool (s : Stream q) (n : ℕ) := expandAt (alive s 5) n
def keys10 (s : Stream q) := pool s 5 ∪ shift (pool s 5)
theorem count10 (s : Stream q) : (keys10 s).card ≤ 33*(alive s 5).card := by
  have h := card_union_add_card_inter (pool s 5) (shift (pool s 5))
  rw [shift_card] at h
  have e := expansion (alive s 5) 5
  have p := inside_card (pool s 5)
  have hh := inside_card (alive s 5)
  unfold inside at *
  unfold keys10 pool at *
  omega

theorem pool_mem {i n : ℕ} (h : i ∈ pool s n) :
    i / 2^n ∈ alive s 5 ∧ i < 32*2^n := by
  unfold pool at h
  induction n generalizing i with
  | zero =>
    rw [expandAt] at h
    simpa using And.intro h (show i < 32 from size s h)
  | succ n ih =>
    rw [expandAt,children_mem] at h
    obtain ⟨ha,hb⟩ := ih h
    rw [Nat.pow_succ, Nat.mul_comm _ 2, ← Nat.div_div_eq_div_mul]
    exact ⟨ha,by omega⟩

def points (s : Stream q) (n u : ℕ) :=
  (pool s n).filter (fun i => site s (5+n) i = u)

theorem total_points (s : Stream q) (n : ℕ) :
    (∑ u ∈ range 2049, (points s n u).card) = (alive s 5).card * 2^n := by
  have e : (range 2049).biUnion (points s n) = pool s n := by
    ext i
    rw [mem_biUnion]
    exact ⟨fun ⟨_,_,h⟩ => (mem_filter.mp h).1,
      fun h => ⟨_,mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 2049)),mem_filter.mpr ⟨h,rfl⟩⟩⟩
  have hd : (range 2049 : Set ℕ).PairwiseDisjoint (points s n) := by
    intro x _ y _ ne
    exact disjoint_left.mpr (fun _ hx hy => ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))
  rw [← card_biUnion hd, e]
  exact (expansion _ _).1

theorem point_bound (s : Stream q) {n : ℕ} (hn : n ≤ 11) (u : ℕ) :
    (points s n u).card ≤ (alive s 5).card := by
  apply card_le_card_of_injOn (fun i => i / 2^n)
  · exact fun _ h => (pool_mem (mem_filter.mp h).1).1
  · intro i hi j hj e
    have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have h1 := Nat.mod_lt i (show 0 < 2^n from Nat.pow_pos (by decide))
    have h2 := Nat.mod_lt j (show 0 < 2^n from Nat.pow_pos (by decide))
    have h3 := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    have h4 := Nat.mod_add_div i (2^n)
    have h5 := Nat.mod_add_div j (2^n)
    dsimp only at e
    rw [e] at h4
    unfold site at he
    omega

theorem overall_bound (s : Stream q) (a u : ℕ) :
    (points s (6+a) u).card ≤ 2^a := by
  refine le_trans (b:=(range (2^a)).card) ?_ (card_range _).le
  apply card_le_card_of_injOn (fun i => i/2048)
  · intro i h
    have ht := (pool_mem (mem_filter.mp h).1).2
    rw [Nat.pow_add, ← Nat.mul_assoc] at ht
    exact mem_range.mpr (by dsimp; omega)
  · intro i hi j hj e
    exact distinct s _ e ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
end

variable {q : ℕ} {s : Stream q}
attribute [local irreducible] alive hit

def pay (t : Tracks s) (j : ℕ) (L : Finset ℕ) :=
  (univ : Finset (Fin q)).filter (fun i => (t.p i j).val ∈ L.image (key s j))

theorem site_range {n c : ℕ} (h : c ∈ pool s n ∪ shift (pool s n)) :
    c ≤ 2^(5+n) := by
  rw [Nat.pow_add]
  rcases mem_union.mp h with h|h
  · exact (pool_mem h).2.le
  · have := (pool_mem (shift_mem.mp h).2).2
    omega

theorem included {n : ℕ} {L : Finset ℕ} (t : Tracks s)
    (hl : L ⊆ pool s n ∪ shift (pool s n)) :
    pay t (5+n) L ⊆ hit t (5+n) := by
  intro i h
  obtain ⟨x,hx,e⟩ := mem_image.mp (mem_filter.mp h).2
  exact (hit_iff _ _ _).mpr ⟨_,site_range (hl hx),e⟩

theorem pay_card {n : ℕ} {L : Finset ℕ} (t : Tracks s) (hn : n ≤ 5)
    (hl : L ⊆ pool s n ∪ shift (pool s n)) :
    (marked s (5+n) L).card ≤ (pay t (5+n) L).card := by
  have he : (marked s (5+n) L).image (key s (5+n)) ⊆
      (pay t (5+n) L).image (fun i => (t.p i (5+n)).val) := by
    intro x h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨h1,h2⟩ := mem_filter.mp hy
    obtain ⟨i,hi⟩ := t.cover _ _ h2
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨_,h1,hi.symm⟩⟩,hi⟩
  have h := (card_le_card he).trans card_image_le
  rw [card_image_of_injOn] at h
  · exact h
  · intro x hx y hy he
    have a := site_range (hl (mem_filter.mp hx).1)
    have b := site_range (hl (mem_filter.mp hy).1)
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5+n ≤ 10 by omega)
    unfold key at he
    omega

theorem at10 (t : Tracks s) :
    (lost s 10).card ≤ 2*(pay t 10 (keys10 s)).card := by
  have h := marked_bound s 10 (pool s 5) (covers s 5 5) (by decide)
  rw [← marked_total] at h
  have h1 := card_le_card (show marked s 10 (pool s 5) ⊆ marked s 10 (keys10 s)
    from filter_subset_filter _ subset_union_left)
  have h2 := card_le_card (show marked s 10 (shift (pool s 5)) ⊆ marked s 10 (keys10 s)
    from filter_subset_filter _ subset_union_right)
  have hh : (marked s 10 (keys10 s)).card ≤ (pay t 10 (keys10 s)).card :=
    pay_card (n:=5) t (by decide) Subset.rfl
  omega

structure Emissions (s : Stream q) where
  u : Fin q → ℕ → ℕ
  cover : ∀ j, ∀ x ∈ s.S j, ∃ i, u i j = x

theorem emitted (e : Emissions s) {a : ℕ} (ha : 1 ≤ a) :
    (lost s (10+a)).card ≤ ∑ i, (points s (6+a) (e.u i (11+a))).card := by
  refine le_trans (card_le_card ?_) (card_biUnion_le (s:=univ)
    (t:=fun i => points s (6+a) (e.u i (11+a))))
  intro y h
  obtain ⟨h1,h2⟩ := mem_sdiff.mp h
  have hu := children_mem.mp h1
  have hcut : cut s (10+a) y := by
    by_contra hn
    exact h2 ((step s).mpr ⟨hu,hn⟩)
  unfold cut at hcut
  rw [if_neg (by omega), show 10+a+1=11+a by omega] at hcut
  obtain ⟨i,hi⟩ := e.cover _ _ hcut
  refine mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨?_,?_⟩⟩
  · unfold pool
    rw [show 6+a=5+a+1 by omega, expandAt,children_mem]
    rw [show 10+a=5+(5+a) by omega] at hu
    exact covers s 5 (5+a) hu
  · rw [hi,show 5+(6+a)=11+a by omega]
end

section
variable {q : ℕ} {s : Stream q}
attribute [local irreducible] alive hit
set_option maxHeartbeats 500000

def lateFee (w : ℕ → ℕ) (t : Tracks s) (e : Emissions s) (i : Fin q) :=
  (if i ∈ pay t 10 (keys10 s) then 2*w 6 else 0) +
    ∑ k ∈ range 5, w (7+k) * (points s (6+(k+1)) (e.u i (11+(k+1)))).card

def lateCap (w : ℕ → ℕ) (b : ℕ) :=
  ∑ k ∈ range 5, w (7+k) * min b (2^(k+1))

def fee (w : ℕ → ℕ) (t : Tracks s) (n : ℕ) (i : Fin q) :=
  (if n ≠ 0 ∧ i ∈ pay t (5+n) (inside (pool s n)) then 2*w (n+1) else 0) +
  (if i ∈ pay t (5+n) (fringe (pool s n)) then w (n+1) else 0)

def shared (w : ℕ → ℕ) (s : Stream q) :=
  2*w 1 * (marked s 5 (inside (alive s 5))).card

theorem late_bound_one (w : ℕ → ℕ) (t : Tracks s) (e : Emissions s) (i : Fin q) :
    lateFee w t e i ≤ (if i ∈ pay t 10 (keys10 s) then 2*w 6 else 0) +
      lateCap w (alive s 5).card := by
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro k hk
  have h := mem_range.mp hk
  apply Nat.mul_le_mul_left
  exact le_min (point_bound s (by omega) _) (overall_bound s (k+1) _)

private theorem total (m : ℕ) (F : Finset (Fin q)) :
    (∑ i, if i ∈ F then m else 0) = m * F.card := by
  rw [sum_ite_mem univ F (fun _ => m), univ_inter, sum_const, smul_eq_mul,Nat.mul_comm]

theorem late_sum (w : ℕ → ℕ) (t : Tracks s) (e : Emissions s) :
    w 6 * (lost s 10).card +
      (∑ k ∈ range 5, w (7+k) * (lost s (10+(k+1))).card) ≤ ∑ i, lateFee w t e i := by
  unfold lateFee
  rw [sum_add_distrib, total,sum_comm (s:=univ) (t:=range 5)]
  apply Nat.add_le_add
  · rw [Nat.mul_comm 2 _, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (at10 t)
  · apply sum_le_sum
    intro k _
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (emitted e (by omega))

theorem early_one (w : ℕ → ℕ) (t : Tracks s) {n : ℕ} (hn : n < 5) :
    w (n+1) * (lost s (5+n)).card ≤
      (if n = 0 then shared w s else 0) + ∑ i, fee w t n i := by
  have h := marked_bound s (5+n) (pool s n) (covers s 5 n) (by omega)
  have h1 := pay_card (s:=s) (L:=inside (pool s n)) (n:=n) t (by omega)
    (fun _ m => mem_union.mpr (.inl (mem_inter.mp m).1))
  have h2 := pay_card (s:=s) (L:=fringe (pool s n)) (n:=n) t (by omega) (by
    intro i m
    rcases mem_union.mp m with h|h
    · exact mem_union.mpr (.inl (run_mem.mp h).1)
    · exact mem_union.mpr (.inr (mem_sdiff.mp h).1))
  refine (Nat.mul_le_mul_left _ h).trans ?_
  unfold fee
  rw [Nat.mul_add,sum_add_distrib,total,← Nat.add_assoc,← Nat.mul_assoc,Nat.mul_comm _ 2]
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ h2)
  by_cases hn0 : n = 0
  · subst n
    simp [shared,pool,expandAt]
  · simp only [hn0, ne_eq,not_false_eq_true,true_and,if_false,zero_add,total]
    exact Nat.mul_le_mul_left _ h1

theorem combined {m : ℕ} (d : Dual m) (t : Tracks s) (e : Emissions s) (hq : q ≤ m) :
    d.w 0 * (alive s 5).card ≤ shared d.w s +
      ∑ i, ((∑ n ∈ range 5, fee d.w t n i) + lateFee d.w t e i) := by
  refine (necessary d s hq).trans ?_
  have h := sum_le_sum (s:=range 5) (fun n h => early_one d.w t (mem_range.mp h))
  rw [sum_add_distrib, sum_ite_eq' _ 0,if_pos (mem_range.mpr (show 0 < 5 by decide))] at h
  rw [sum_range_add (n:=5) (m:=6), sum_range_succ' (n:=5), sum_add_distrib (s:=univ),
    sum_comm (s:=univ) (t:=range 5),← Nat.add_assoc (shared d.w s)]
  apply Nat.add_le_add h
  refine le_trans ?_ (late_sum d.w t e)
  rw [Nat.add_comm]
  apply Nat.add_le_add (le_refl _)
  apply sum_le_sum
  intro k _
  rw [show 5+(k+1)+1=7+k by omega, show 5+(5+(k+1))=10+(k+1) by omega]
end

variable {q : ℕ} {s : Stream q}
attribute [local irreducible] alive hit

theorem no_fee (w : ℕ → ℕ) (t : Tracks s) (i : Fin q)
    (hi : i ∈ hit t 4) (n : ℕ) (hn : n < 5) : fee w t n i = 0 := by
  have hn' : i ∉ hit t (5+n) := fun h => exclusive t hi h (by omega) (by omega)
  have h1 : i ∉ pay t (5+n) (inside (pool s n)) := fun h =>
    hn' (included t (fun _ m => mem_union.mpr (.inl (mem_inter.mp m).1)) h)
  have h2 : i ∉ pay t (5+n) (fringe (pool s n)) := by
    intro m
    apply hn'
    refine included t ?_ m
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact mem_union.mpr (.inl (run_mem.mp h).1)
    · exact mem_union.mpr (.inr (mem_sdiff.mp h).1)
  simp [fee,h1,h2]

def witnessKeys (s : Stream q) := (range 17).filter (fun x => key s 4 x ∈ s.V 4)

theorem active_count (s : Stream q) :
    (witnessKeys s).card = interiors s + ends s := by
  have h (L : Finset ℕ) : L.card = ∑ _i ∈ L, (1:ℕ) := by simp
  rw [witnessKeys,h,sum_filter,sum_range_succ (n:=16),sum_range_succ' (n:=15)]
  unfold interiors ends hot
  omega

theorem ends_count (s : Stream q) :
    (∑ c ∈ witnessKeys s, if c = 0 ∨ c = 16 then 1 else 0) = ends s := by
  rw [witnessKeys,sum_filter,sum_range_succ (n:=16),sum_range_succ' (n:=15)]
  have hp : (∑ i ∈ range 15, if key s 4 (i+1) ∈ s.V 4 then
      (if i+1 = 0 ∨ i+1 = 16 then 1 else 0) else 0) = (0 : ℕ) := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [if_neg (show ¬(i+1 = 0 ∨ i+1 = 16) by omega)]
    simp
  rw [hp]
  simp [ends,hot]

theorem choose_witness (t : Tracks s) (hq : 0 < q) :
    ∃ f : ℕ → Fin q, Set.InjOn f (witnessKeys s) ∧
      ∀ c ∈ witnessKeys s, key s 4 c = (t.p (f c) 4).val := by
  have h (c : ℕ) : ∃ i : Fin q, c ∈ witnessKeys s → key s 4 c = (t.p i 4).val := by
    by_cases hc : c ∈ witnessKeys s
    · obtain ⟨i,he⟩ := t.cover _ _ (mem_filter.mp hc).2
      exact ⟨i,fun _ => he.symm⟩
    · exact ⟨⟨0,hq⟩,fun m => (hc m).elim⟩
  let f c := Classical.choose (h c)
  have e : ∀ c ∈ witnessKeys s, key s 4 c = (t.p (f c) 4).val :=
    fun c hc => Classical.choose_spec (h c) hc
  refine ⟨f,?_,e⟩
  intro i hi j hj he
  have a := mem_range.mp (mem_filter.mp hi).1
  have b := mem_range.mp (mem_filter.mp hj).1
  have m := e i hi
  rw [he,← e j hj] at m
  unfold key at m
  omega

def allFee (w : ℕ → ℕ) (t : Tracks s) (e : Emissions s) (i : Fin q) :=
  (∑ n ∈ range 5, fee w t n i) + lateFee w t e i

theorem witness_bound (w : ℕ → ℕ) (t : Tracks s) (e : Emissions s)
    {c : ℕ} {i : Fin q} (hc : c ∈ witnessKeys s) (he : key s 4 c = (t.p i 4).val) :
    allFee w t e i ≤ lateCap w (alive s 5).card + (if c = 0 ∨ c = 16 then 1 else 0)*(2*w 6) := by
  have h := mem_range.mp (mem_filter.mp hc).1
  have h4 := (hit_iff t 4 i).mpr ⟨c,by omega,he⟩
  rw [allFee, sum_eq_zero (fun n hn => no_fee w t i h4 n (mem_range.mp hn)),zero_add]
  refine (late_bound_one w t e i).trans ?_
  by_cases hh : c = 0 ∨ c = 16
  · rw [if_pos hh]
    split <;> omega
  · have hn : i ∉ pay t 10 (keys10 s) := fun h =>
      exclude10 t (by omega) (by omega) he (included t (n:=5) Subset.rfl h)
    rw [if_neg hh,if_neg hn]
    omega

theorem threshold {m : ℕ} (d : Dual m) (t : Tracks s) (e : Emissions s)
    (hq : q ≤ m) (hp : 0 < q) :
    ∃ f : ℕ → Fin q, Set.InjOn f (witnessKeys s) ∧
      (∀ c ∈ witnessKeys s, key s 4 c = (t.p (f c) 4).val) ∧
      (univ \ (witnessKeys s).image f).card = q - (interiors s + ends s) ∧
      d.w 0*(alive s 5).card ≤
        (interiors s + ends s)*lateCap d.w (alive s 5).card + ends s*(2*d.w 6) +
        shared d.w s + ∑ i ∈ univ \ (witnessKeys s).image f, allFee d.w t e i := by
  obtain ⟨f,hf,hk⟩ := choose_witness t hp
  refine ⟨f,hf,hk,?_,?_⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_image_of_injOn hf,active_count,
        card_univ,Fintype.card_fin]
  have h := sum_le_sum (s:=witnessKeys s) (fun c hc => witness_bound d.w t e hc (hk c hc))
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_mul,ends_count,active_count] at h
  have g := sum_sdiff (f:=allFee d.w t e) (subset_univ ((witnessKeys s).image f))
  rw [sum_image hf] at g
  have u : d.w 0*(alive s 5).card ≤ shared d.w s + ∑ i, allFee d.w t e i :=
    combined d t e hq
  omega
end Alias29.Header
