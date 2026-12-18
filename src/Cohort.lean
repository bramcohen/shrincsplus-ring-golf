import SubsetPrice
namespace Short2755.Primary.Trio.Track
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable {J : Type} [DecidableEq J]

theorem repeatRate (f : J → Rate) (l : List J) (r : Rate) (h : ∀ i ∈ l, f i = r) :
    l.map f = List.replicate l.length r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,h a (by simp),ih (fun i hi => h i (by simp [hi])),List.length_cons,
        List.replicate_succ]

def trigger (t : ℕ) (seven : Bool) (n h y : ℕ) :=
  let z : ℚ := if t < 2 then 0 else if t < 4 then 1024/3840 else if t=4 then
      121/(120*4) else if t=5 then 961/(960*4) else 1/4
  let a : ℚ := if t=13 then (if seven then 4/7 else 1/2) else 0
  List.replicate n ((1,z):Rate) ++ List.replicate h ((1,1/2):Rate) ++
    List.replicate y ((1,a):Rate)

def dormant (t : ℕ) : ℚ := if t < 2 then 0 else if t < 4 then 1024/3840 else if t=4 then
      121/(120*4) else if t=5 then 961/(960*4) else 1/4
def recent (t : ℕ) (seven : Bool) : ℚ :=
  if t=13 then (if seven then 4/7 else 1/2) else 0

theorem triggerGroup (t : ℕ) (seven : Bool) (f : J → Rate) (a b c : List J)
    (h : (a++b++c).Nodup) (ha : ∀ i ∈ a, f i = (1,dormant t))
    (hb : ∀ i ∈ b, f i = (1,1/2)) (hc : ∀ i ∈ c, f i = (1,recent t seven))
    (g : ℕ → ℚ) :
    (∑ u ∈ (a++b++c).toFinset.powerset, weight f (a++b++c).toFinset u * g u.card) =
      ∑ r ∈ range (a.length+b.length+c.length+1),
        poly (trigger t seven a.length b.length c.length) r * g r := by
  rw [groupCost f _ h]
  simp only [List.map_append,repeatRate f a _ ha,repeatRate f b _ hb,repeatRate f c _ hc,
    List.length_append]
  rfl

def bern (q : ℚ) : Rate := (1-q,q)
def wrap (u x y n : ℕ) :=
  List.replicate u (bern (1/2)) ++ List.replicate x (bern (1/8)) ++
    List.replicate y (bern (1/64)) ++ List.replicate n (bern (1/256))

theorem wrapGroup (f : J → Rate) (a b c d : List J)
    (h : (a++b++c++d).Nodup) (ha : ∀ i ∈ a, f i = bern (1/2))
    (hb : ∀ i ∈ b, f i = bern (1/8)) (hc : ∀ i ∈ c, f i = bern (1/64))
    (hd : ∀ i ∈ d, f i = bern (1/256)) (g : ℕ → ℚ) :
    (∑ u ∈ (a++b++c++d).toFinset.powerset, weight f (a++b++c++d).toFinset u * g u.card) =
      ∑ r ∈ range (a.length+b.length+c.length+d.length+1),
        poly (wrap a.length b.length c.length d.length) r * g r := by
  rw [groupCost f _ h]
  simp only [List.map_append,repeatRate f a _ ha,repeatRate f b _ hb,repeatRate f c _ hc,
    repeatRate f d _ hd,List.length_append]
  rfl

theorem oldAge (t : ℕ) : 0 ≤ dormant t ∧ dormant t ≤ 1/2 := by
  unfold dormant
  split_ifs <;> norm_num

theorem ageFour (q k x y z h n r occupied : ℕ)
    (total : q = k+x+y+z+h+n) (selected : r ≤ z+h+n)
    (fromZ : occupied ≤ z) (others : r ≤ occupied+h+n) :
    z-occupied ≤ min z (q-k-r-x-y) ∧
    k+r+x+y+min z (q-k-r-x-y) ≤ q := by omega

#print axioms triggerGroup
#print axioms wrapGroup
#print axioms ageFour
end
end Short2755.Primary.Trio.Track
