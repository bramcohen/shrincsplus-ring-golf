import Uniform2754LateProductSlots
import Uniform2754ChainPrefixProofFineGrid
import Uniform2754ChainPrefixProofShift
namespace Uniform2754.LateProduct
open Short2755.Primary.RootGame.Alias29.Reentry
open Paired Paired.Forest.Single.Prefix
open Paired.Forest.Single.Prefix.Mixed
section
theorem eval_eq (xs : List Half) (f : Table) : eval xs f = schedule xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons p xs ih => exact ih _

/-- Factors paid by the three cohorts after dividing out the proposed
row bound. The two premiums apply to just one member of their group. -/
structure Ratios where
  x : ℚ
  y : ℚ
  z : ℚ
  py : ℚ
  pz : ℚ

def makeSlot (a : ℚ) (p : Half) : Slot := ⟨a,p.1,p.2⟩

def regular (a : ℕ) (r : ℚ) := makeSlot r (Fine.quoteRate a 0 1)
def marked (a t : ℕ) (r p : ℚ) := makeSlot (r*p) (Fine.quoteRate a t (budget t))

def extra (a t : ℕ) (r p : ℚ) :=
  if t=0 then [] else [marked a t r p]

def cohort (a t n : ℕ) (r p : ℚ) :=
  extra a t r p ++ List.replicate (n-(extra a t r p).length) (regular a r)

def premium (p : ℚ) (t : ℕ) := if t=0 then (1:ℚ) else p

theorem cohort_rates (a t n : ℕ) (r p : ℚ) (legal : n=0 → t=0) :
    (cohort a t n r p).map Slot.rates = Fine.group a t n := by
  by_cases h : t=0
  · subst t
    cases n with
    | zero => rfl
    | succ n =>
      simp only [cohort,extra,if_true,List.nil_append,List.length_nil,Nat.sub_zero,
        List.map_cons,List.map_replicate,Fine.group,stack,List.replicate_succ]
      rfl
  cases n with
  | zero => exact (h (legal rfl)).elim
  | succ n =>
    simp only [cohort,extra,if_neg h,List.length_cons,List.length_nil,
      Nat.succ_sub_succ_eq_sub,Nat.sub_zero,List.cons_append,List.nil_append,
      List.map_cons,List.map_replicate,Fine.group,stack]
    rfl

theorem cohort_prod (a t n : ℕ) (r p : ℚ) (legal : n=0 → t=0) :
    ((cohort a t n r p).map Slot.ratio).prod = r^n * premium p t := by
  by_cases h : t=0
  · simp [cohort,extra,h,premium,regular,makeSlot]
  cases n with
  | zero => exact (h (legal rfl)).elim
  | succ n =>
    simp [cohort,extra,h,premium,regular,makeSlot,marked,pow_succ]
    ring

def idle (r : Ratios) : Slot := ⟨r.x,0,0⟩
def fresh (u b : ℕ) : Slot := ⟨1,startRate u b,startRate u b⟩

def batch (r : Ratios) (n u b : ℕ) (w : Window) :=
  List.replicate w.x (idle r) ++ (cohort 2 w.ty w.y r.y r.py ++
  (cohort 3 w.tz w.z r.z r.pz ++ List.replicate (n-w.k-w.x-w.y-w.z) (fresh u b)))

def Legal (w : Window) := (w.y=0 → w.ty=0) ∧ (w.z=0 → w.tz=0)

def charge (r : Ratios) (w : Window) :=
  r.x^w.x * (r.y^w.y * premium r.py w.ty) * (r.z^w.z * premium r.pz w.tz)

theorem batch_eq (r : Ratios) (n u b : ℕ) (w : Window) (h : Legal w) (f : Table) :
    run (batch r n u b w) f =
      fun a l => charge r w * schedule (Fine.grid n u b w) f a l := by
  have eq := factor (batch r n u b w) f 1
  simp only [one_mul,mul_one,eval_eq,batch,List.map_append,List.map_replicate,
    List.prod_append,List.prod_replicate,cohort_rates _ _ _ _ _ h.1,cohort_rates _ _ _ _ _ h.2,
    cohort_prod _ _ _ _ _ h.1,cohort_prod _ _ _ _ _ h.2] at eq
  unfold batch
  rw [eq]
  change (fun a l => r.x ^ w.x * (_ * (_ * (1:ℚ)^_)) *
    schedule (List.replicate w.x 0 ++ Fine.grid n u b w) f a l) = _
  rw [noneLeft,one_pow,mul_one,←mul_assoc]
  rfl


def Ratios.safe (r : Ratios) := 0 ≤ r.x ∧ 0 ≤ r.y ∧ 0 ≤ r.z ∧ 0 ≤ r.py ∧ 0 ≤ r.pz

def ordinary (r : Ratios) (u b : ℕ) (p : Slot) :=
  p = idle r ∨ p = regular 2 r.y ∨ p = regular 3 r.z ∨ p = fresh u b

def specials (r : Ratios) (ps : List Slot) :=
  ∃ y z : ℕ, ps = extra 3 z r.z r.pz ++ extra 2 y r.y r.py

theorem marked_safe {r p : ℚ} (hr : 0 ≤ r) (hp : 0 ≤ p) (a t : ℕ) :
    (marked a t r p).safe := by
  refine ⟨mul_nonneg hr hp,?_,?_⟩ <;>
    simp only [marked,makeSlot,Fine.quoteRate] <;> split <;> positivity

theorem extras_safe {r p : ℚ} (hr : 0 ≤ r) (hp : 0 ≤ p) (a t : ℕ) :
    ∀ q ∈ extra a t r p, q.safe := by
  intro q h
  unfold extra at h
  split at h
  · simp at h
  rw [List.mem_singleton] at h
  exact h.symm ▸ marked_safe hr hp a t

theorem arranged (x y z f p q : List Slot) :
    (x ++ ((p ++ y) ++ ((q ++ z) ++ f))).Perm ((x ++ y ++ z ++ f) ++ (q ++ p)) := by
  simp only [List.append_assoc]
  apply List.Perm.append_left
  refine List.Perm.trans List.perm_append_comm ?_
  simp only [List.append_assoc]
  apply List.Perm.append_left
  have h : (q ++ (z ++ f)).Perm ((z ++ f) ++ q) := List.perm_append_comm
  simpa only [List.append_assoc] using h.append_right p

theorem extra_len {n t : ℕ} (h : n=0 → t=0) (a : ℕ) (r p : ℚ) :
    (extra a t r p).length ≤ n := by
  unfold extra
  split <;> simp <;> omega


theorem batch_bound {r : Ratios} {n u b : ℕ} {w : Window} {f : Table}
    {W : ℕ → Table} {cap : ℚ} (hr : r.safe) (h : Legal w)
    (hw : w.k+w.x+w.y+w.z ≤ n)
    (rows : Rows (ordinary r u b) (n-w.k) f W)
    (last : Ends (specials r) (n-w.k) W cap) :
    charge r w * schedule (Fine.grid n u b w) f 0 0 ≤ cap := by
  change (fun a l => charge r w * schedule (Fine.grid n u b w) f a l) 0 0 ≤ cap
  rw [← batch_eq r n u b w h f]
  unfold batch cohort
  apply finish rows last (arranged _ _ _ _ _ _)
  · simp only [List.length_append,List.length_replicate]
    have := extra_len h.1 2 r.y r.py
    have := extra_len h.2 3 r.z r.pz
    omega
  · intro p hp
    simp only [List.mem_append,List.mem_replicate] at hp
    rcases hr with ⟨hx,hy,hz,_,_⟩
    rcases hp with ((⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩
    · exact ⟨⟨hx,le_rfl,le_rfl⟩,.inl rfl⟩
    · refine ⟨⟨hy,?_,?_⟩,.inr (.inl rfl)⟩ <;> norm_num [regular,makeSlot,Fine.quoteRate]
    · refine ⟨⟨hz,?_,?_⟩,.inr (.inr (.inl rfl))⟩ <;> norm_num [regular,makeSlot,Fine.quoteRate]
    · have hs : 0 ≤ startRate u b := by unfold startRate; positivity
      exact ⟨⟨zero_le_one,hs,hs⟩,.inr (.inr (.inr rfl))⟩
  · intro p hp
    rcases hr with ⟨_,hy,hz,hpy,hpz⟩
    exact (List.mem_append.mp hp).elim (extras_safe hz hpz _ _ p) (extras_safe hy hpy _ _ p)
  · exact ⟨w.ty,w.tz,rfl⟩

#print axioms batch_bound
end

structure Bank where
  X : ℚ
  Y : ℚ
  Z : ℚ
  P : ℚ
  Q : ℚ
  R : ℚ

def Bank.valid (a : Bank) :=
  0 < a.X ∧ 0 < a.Y ∧ 1 ≤ a.Z ∧ 0 < a.P ∧ 0 < a.Q ∧ 1 ≤ a.R

def weight (a : Bank) (w : Window) :=
  a.X^w.x * premium a.P w.tx * (a.Y^w.y * premium a.Q w.ty) *
    (a.Z^w.z * premium a.R w.tz)

def ratio (a d : Bank) : Ratios :=
  ⟨d.Y/a.X,d.Z/a.Y,1/a.Z,d.R/a.Q,1/a.R⟩

def carry (d : Bank) (w : Window) :=
  d.Y^w.x * premium d.Q w.tx * (d.Z^w.y * premium d.R w.ty)

theorem premium_pos {p : ℚ} (hp : 0 < p) (t : ℕ) : 0 < premium p t := by
  unfold premium
  split <;> positivity

theorem weight_pos {a : Bank} (ha : a.valid) (w : Window) : 0 < weight a w := by
  obtain ⟨hx,hy,hz,hp,hq,hr⟩ := ha
  have := premium_pos hp w.tx
  have := premium_pos hq w.ty
  have := premium_pos (zero_lt_one.trans_le hr) w.tz
  unfold weight
  positivity


theorem ratio_safe {a d : Bank} (ha : a.valid) (hd : d.valid) : (ratio a d).safe := by
  obtain ⟨_,hy,hz,_,_,hr⟩ := hd
  obtain ⟨hx,hy',hz',_,hq,hr'⟩ := ha
  unfold Ratios.safe ratio
  dsimp
  exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity⟩

theorem premium_cancel {p : ℚ} (hp : 0 < p) (q : ℚ) (t : ℕ) :
    premium p t * premium (q/p) t = premium q t := by
  unfold premium
  split
  · exact one_mul _
  exact mul_div_cancel₀ _ hp.ne'

theorem charge_eq {a d : Bank} (ha : a.valid) (link : a.P=d.Q) (w : Window) :
    weight a w * charge (ratio a d) w = carry d w := by
  obtain ⟨hx,hy,hz,_,hq,hr⟩ := ha
  have cancel (p q : ℚ) (hp : 0<p) (i : ℕ) :
      p^i * (q/p)^i = q^i := by rw [← mul_pow,mul_div_cancel₀ _ hp.ne']
  unfold weight charge ratio carry
  dsimp only
  rw [link]
  calc
    _ = (a.X^w.x * (d.Y/a.X)^w.x) * premium d.Q w.tx *
        ((a.Y^w.y * (d.Z/a.Y)^w.y) * (premium a.Q w.ty * premium (d.R/a.Q) w.ty)) *
        ((a.Z^w.z * (1/a.Z)^w.z) * (premium a.R w.tz * premium (1/a.R) w.tz)) := by ring
    _ = _ := by
      rw [cancel _ _ hx,cancel _ _ hy,cancel _ _ (zero_lt_one.trans_le hz),
        premium_cancel hq,premium_cancel (zero_lt_one.trans_le hr)]
      simp [premium]

def Valid (n : ℕ) (w : Window) :=
  w.k+w.x+w.y+w.z ≤ n ∧ (w.x=0 → w.tx=0) ∧ Legal w

theorem valid_move {n j s t : ℕ} {w : Window} (h : Valid n w)
    (hj : j+w.x ≤ n) (hs : s ≤ j) (ht : t ≠ 0 → s < j) :
    Valid n (move w n j s t) := by
  unfold Valid Legal move
  dsimp
  exact ⟨by omega,by omega,h.2.1,fun e => if_pos e⟩

theorem weight_move {d : Bank} (hd : d.valid) (n j s t : ℕ) (w : Window) :
    weight d (move w n j s t) ≤ d.X^(j-s) * premium d.P t * carry d w := by
  obtain ⟨hx,hy,hz,hp,hq,hr⟩ := hd
  have := premium_pos hp t
  have := premium_pos hq w.tx
  unfold weight move carry
  dsimp only
  rw [← mul_assoc _ _ (d.Z^w.y * premium d.R w.ty)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul (pow_le_pow_right₀ hz (min_le_left _ _)) _ _ (by positivity)
  · split
    · simp only [premium,if_true]
      split <;> first | exact le_rfl | exact hr
    · exact le_rfl
  · exact (premium_pos (zero_lt_one.trans_le hr) _).le

#print axioms weight_move
end Uniform2754.LateProduct
