import Uniform2752InteriorFoldHelpers
import Uniform2752InteriorParamFields
import Uniform2752InteriorParamMargin
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
noncomputable section
open Finset Contacts Paths Batch Helpers
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem congruent (x y : Nat) (e : x%2049 = y%2049) :
    ∃ a b : Nat, x + 2049*a = y + 2049*b := by
  refine ⟨y/2049,x/2049,?_⟩
  have h := Nat.mod_add_div x 2049
  rw [e] at h
  calc
    _ = (y%2049 + 2049*(x/2049)) + 2049*(y/2049) := by rw [h]
    _ = _ := by rw [Nat.add_right_comm, Nat.mod_add_div]
theorem short_arith (base a b i : Nat) (ha : a < 1024) (hb : b < 1024) (hi : i ≤ 1) :
    (base+a)%2049 ≠ ((base+b)%2049+1024+i)%2049 := by
  rw [Nat.add_assoc _ 1024, Nat.mod_add_mod]
  intro eq
  obtain ⟨u,v,h⟩ := congruent _ _ eq
  have aligned : base + (a + 2049*u) = base + (b + (1024+i) + 2049*v) := by
    simpa only [Nat.add_assoc] using h
  have same := Nat.add_left_cancel aligned
  rcases Nat.lt_or_ge v u with lt|le
  · have small : b+(1024+i) < 2049 :=
      Nat.add_lt_add_of_lt_of_le hb (Nat.add_le_add_left hi 1024)
    have lower := Nat.mul_le_mul_left 2049 lt
    rw [Nat.mul_succ, Nat.add_comm] at lower
    exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right small (2049*v))
      (Nat.le_trans lower (Nat.le_add_left _ a)))) same.symm
  · have lt : a < b+(1024+i) := Nat.lt_of_lt_of_le ha
      (Nat.le_trans (Nat.le_add_right 1024 i) (Nat.le_add_left _ b))
    exact (Nat.ne_of_lt (Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_left 2049 le))) same
theorem next_site (base a i : Nat) :
    (2*((base+a)%2049)+i)%2049 = (2*base+(2*a+i))%2049 := by
  rw [← Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.mul_add, Nat.add_assoc]
theorem child_unique (x y i : Nat) (hx : x < 2049) (hy : y < 2049)
    (eq : (2*x+i)%2049 = (2*y+i)%2049) : x = y := by
  obtain ⟨u,v,h⟩ := congruent _ _ eq
  rw [Nat.add_right_comm _ i,Nat.add_right_comm (2*y) i] at h
  have cancel := Nat.add_right_cancel h
  have same := congrArg (fun t => 1025*t%2049) cancel
  simp only [Nat.mul_add, Nat.mul_left_comm 1025 2049,Nat.add_mul_mod_self_left,
    ← Nat.mul_assoc 1025 2, show 1025*2 = 1+2049 by rfl,Nat.add_mul,Nat.one_mul,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at same
  exact same
theorem other_child (y : Nat) (v : Bool) :
    (2*((y+1024+v.toNat)%2049)+(!v).toNat)%2049 = (2*y+v.toNat)%2049 := by
  rw [Nat.add_assoc y, next_site]
  have h : 2*(1024+v.toNat)+(!v).toNat = v.toNat+2049 := by cases v <;> rfl
  rw [h, ← Nat.add_assoc, Nat.add_mod_right]
theorem arrival_arith (x y : Nat) (hx : x < 2049) (hy : y < 2049) (u v : Bool) :
    (x = (y+1024+v.toNat)%2049 ∧ u = !v) ↔
      (2*x+u.toNat)%2049 = (2*y+v.toNat)%2049 ∧ x ≠ y := by
  constructor
  · rintro ⟨rfl,rfl⟩
    refine ⟨other_child y v,?_⟩
    have h := short_arith y 0 0 v.toNat (by decide) (by decide) (by cases v <;> decide)
    rw [Nat.add_zero,Nat.mod_eq_of_lt hy] at h
    exact Ne.symm h
  · rintro ⟨same,ne⟩
    have diff : u ≠ v := by
      rintro rfl
      exact ne (child_unique _ _ _ hx hy same)
    have opposite : u = !v := by cases u <;> cases v <;> simp_all
    rw [opposite] at same
    exact ⟨child_unique _ _ _ hx (Nat.mod_lt _ (by decide : 0 < 2049))
      (same.trans (other_child y v).symm),opposite⟩

variable {k : Fin 3} {r x : Ticket} {t : ℕ}

theorem moves (k : Fin 3) (x : Ticket) (t : ℕ) :
    site k x (t+1) = (2*site k x t+(Event.turn x t).toNat)%2049 := rfl

theorem arrival_iff : ArrivesAt k r x t ↔
    site k x (t+1) = site k r (t+1) ∧ site k x t ≠ site k r t :=
  arrival_arith _ _ ((Event.path k x).site t).isLt ((Event.path k r).site t).isLt
    (Event.turn x t) (Event.turn r t)

theorem appendBit {d x : Nat} (h : x < 2^d) (b : Bool) :
    2*x+b.toNat < 2^(d+1) := by
  rw [Nat.pow_succ,Nat.mul_comm _ 2]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by cases b <;> decide : b.toNat < 2) (2*x))
    (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h))

theorem translated (start : site k x t = site k r t) (d : ℕ) :
    ∃ b i j : ℕ, i < 2^d ∧ j < 2^d ∧
      site k x (t+d) = (b+i)%2049 ∧ site k r (t+d) = (b+j)%2049 := by
  induction d with
  | zero =>
    refine ⟨site k r t,0,0,by decide,by decide,?_⟩
    simp only [Nat.add_zero,Nat.mod_eq_of_lt
      (show site k r t < 2049 from ((Event.path k r).site t).isLt)]
    exact ⟨start,True.intro⟩
  | succ d ih =>
    obtain ⟨b,i,j,hi,hj,hx,hr⟩ := ih
    refine ⟨2*b,2*i+(Event.turn x (t+d)).toNat,2*j+(Event.turn r (t+d)).toNat,
      ?_,?_,?_,?_⟩
    · exact appendBit hi _
    · exact appendBit hj _
    · rw [← Nat.add_assoc,moves,hx,next_site]
    · rw [← Nat.add_assoc,moves,hr,next_site]

theorem noArrival (start : site k x t = site k r t) {s : ℕ}
    (lo : t ≤ s) (hi : s ≤ t+10) : ¬ ArrivesAt k r x s := by
  obtain ⟨b,i,j,hi',hj,hx,hr⟩ := translated start (s-t)
  rw [Nat.add_sub_of_le lo] at hx hr
  have cap : 2^(s-t) ≤ (1024 : ℕ) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm]; exact hi))
  intro arrive
  have eq := arrive.1
  unfold arrivalSite at eq
  rw [hx,hr] at eq
  exact short_arith b i j (Event.turn r s).toNat (Nat.lt_of_lt_of_le hi' cap) (Nat.lt_of_lt_of_le hj cap)
    (by cases Event.turn r s <;> decide) eq
end
noncomputable section
open Finset Contacts Paths Batch Helpers
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket)

def centersAt (t : ℕ) := univ.filter fun i => site k (a i) t = site k r t
def arrive (t : ℕ) := univ.filter fun i => ArrivesAt k r (a i) t
def leave (t : ℕ) := centersAt k a r t \ centersAt k a r (t+1)
def arrivals (t n : ℕ) := (range n).biUnion fun j => arrive k a r (t+j)
def exits (t n : ℕ) := (range n).biUnion fun j => leave k a r (t+j)

theorem enter (t : ℕ) :
    arrive k a r t = centersAt k a r (t+1) \ centersAt k a r t := by
  ext i
  simp [arrive,centersAt,arrival_iff]

theorem fresh (t n : ℕ) (small : n ≤ 10) :
    Disjoint (centersAt k a r t ∪ arrivals k a r t n) (arrive k a r (t+n)) := by
  refine disjoint_left.mpr fun i prior next => ?_
  have hit := (mem_filter.mp next).2
  rcases mem_union.mp prior with start|later
  · exact noArrival (s := t+n) (mem_filter.mp start).2 (by omega) (by omega) hit
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp later
  have lt := mem_range.mp hj
  exact noArrival (s := t+n) (arrival_iff.mp (mem_filter.mp h).2).1 (by omega) (by omega) hit

theorem balance (t n : ℕ) (small : n ≤ 11) :
    centersAt k a r t ∪ arrivals k a r t n = exits k a r t n ∪ centersAt k a r (t+n) ∧
    Disjoint (exits k a r t n) (centersAt k a r (t+n)) ∧
    Disjoint (centersAt k a r t) (arrivals k a r t n) := by
  induction n with
  | zero => simp [arrivals,exits]
  | succ n ih =>
    obtain ⟨prev,separate,old⟩ := ih (by omega)
    have new := fresh k a r t n (by omega)
    have au : arrivals k a r t (n+1) = arrive k a r (t+n) ∪ arrivals k a r t n := by
      simp only [arrivals,range_add_one,biUnion_insert]
    have eu : exits k a r t (n+1) = leave k a r (t+n) ∪ exits k a r t n := by
      simp only [exits,range_add_one,biUnion_insert]
    rw [au,eu,Nat.add_succ]
    refine ⟨?_,?_,?_⟩
    · rw [enter,union_left_comm,prev]
      ext i
      simp only [leave,mem_union,mem_sdiff]
      tauto
    · rw [prev,enter] at new
      refine disjoint_left.mpr fun i h live => ?_
      rcases mem_union.mp h with last|past
      · exact (mem_sdiff.mp last).2 live
      exact disjoint_left.mp new (mem_union_left _ past)
        (mem_sdiff.mpr ⟨live,disjoint_left.mp separate past⟩)
    · refine disjoint_left.mpr fun i start h => ?_
      rcases mem_union.mp h with last|past
      · exact disjoint_left.mp new (mem_union_left _ start) last
      exact disjoint_left.mp old start past

theorem counts (t : ℕ) :
    (centersAt k a r t).card + (arrivals k a r t 4).card =
      (exits k a r t 4).card + (centersAt k a r (t+4)).card := by
  obtain ⟨eq,out,inc⟩ := balance k a r t 4 (by decide)
  rw [← card_union_of_disjoint inc,eq,card_union_of_disjoint out]

theorem splitExits (t n : ℕ) (small : n ≤ 11) :
    Disjoint (exits k a r t n) (leave k a r (t+n)) :=
  disjoint_left.mpr fun _ old last =>
    disjoint_left.mp (balance k a r t n small).2.1 old (mem_sdiff.mp last).1
end
noncomputable section
open Finset Contacts Paths Batch Helpers
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2752.Spill (hits)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {k : Fin 3} {q : ℕ} {a : Bucket q} {r : Ticket}

theorem arrivals_hits (b : Fin 11) :
    arrivals k a r (4*b.val) 4 = hits (B₄ k q r b) a := by
  ext i
  simp only [arrivals,arrive,hits,B₄,mem_biUnion,mem_filter,mem_univ,true_and] <;> rfl

theorem terminal_hits :
    centersAt k a r 44 = hits (B₃ k q r 9) a := by
  ext i
  simp only [centersAt,hits,B₃,mem_filter,mem_univ,true_and] <;> rfl

theorem block_limit (ok : Helpers.A k q a r) (b : Fin 11) :
    (arrivals k a r (4*b.val) 4).card ≤ 14 := by
  rw [arrivals_hits b]
  exact le_of_not_gt fun h => ok (.inr (.inr (.inr ⟨b,h⟩)))

theorem extra_limit (ok : Helpers.A k q a r) (t : Fin 44) (remove : Finset (Fin q)) :
    (arrive k a r t.val \ remove).card ≤ 14 := by
  let b : Fin 11 := ⟨t.val/4,by omega⟩
  apply le_trans _ (block_limit ok b)
  apply card_le_card
  intro i hi
  refine mem_biUnion.mpr ⟨t.val%4,mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  rw [show 4*b.val+t.val%4 = t.val by dsimp [b]; omega]
  exact (mem_sdiff.mp hi).1

theorem terminal_limit (ok : Helpers.A k q a r) :
    (centersAt k a r 44).card ≤ 12 := by
  rw [terminal_hits]
  exact le_of_not_gt fun h => ok (.inr (.inr (.inl ⟨9,h⟩)))

def size29 (hq : q ≤ 28) (S : Finset (Fin q)) : Fin 29 :=
  ⟨S.card,Nat.lt_succ_of_le ((card_le_univ S).trans (by simpa using hq))⟩

def measured (hq : q ≤ 28) (a : Bucket q) (r : Ticket) (x : Desc k q) : Desc k q :=
  { x with
    initCenters := centersAt k a r 0
    blockCenters := fun b => size29 hq (centersAt k a r (4*b.val))
    blockExits := fun b => size29 hq (exits k a r (4*b.val) 4) }

theorem measured_counts (hq : q ≤ 28) (x : Desc k q) (b : Fin 11) :
    let t := measured hq a r x
    (t.blockCenters b.castSucc).val + (arrivals k a r (4*b.val) 4).card =
      (t.blockExits b).val + (t.blockCenters b.succ).val := by
  change (centersAt k a r (4*b.val)).card + _ =
    (exits k a r (4*b.val) 4).card + (centersAt k a r (4*(b.val+1))).card
  rw [Nat.mul_add,Nat.mul_one]
  exact counts k a r _

theorem final_flag (x : Desc k q) : (flag x 11).val = 0 ∨ (flag x 11).val = 4 := by
  have endBits : ∀ v : Fin 8, (2*((2*v.val)%8))%8 = 0 ∨ (2*((2*v.val)%8))%8 = 4 := by
    decide +kernel
  exact endBits (flag x 9)

theorem measured_bounds {F : Family k q} (hq : q ≤ 28)
    (actual : ∀ a r, F.E a r → Helpers.A k q a r ∧
      ∃ x, (F.data a r).base = measured hq a r x) : DrawBounds F := by
  intro a r event
  obtain ⟨ok,x,eq⟩ := actual a r event
  try dsimp only
  rw [eq]
  exact ⟨rfl,final_flag _,terminal_limit ok⟩

theorem exit_limit {e : ℕ} (hq : q ≤ 28) (x : Desc k q)
    (cap : (descKey (measured hq a r x)).exits ≤ e) :
    Bands.adjusted k (fun b => (exits k a r (4*b.val) 4).card) ≤ e := cap
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
