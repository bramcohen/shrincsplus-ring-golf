import Uniform2754LateProductSlots
import Uniform2754ChainPrefixProofFineGrid

namespace Uniform2754.LateProduct
open Short2755.Primary.RootGame.Alias29.Reentry
open Paired Paired.Forest.Single.Prefix
open Paired.Forest.Single.Prefix.Mixed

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
end Uniform2754.LateProduct
