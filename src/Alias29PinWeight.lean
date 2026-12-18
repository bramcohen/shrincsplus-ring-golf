import Alias29PinSmallCounts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
def denom : ℕ := 1048576
def readWeight (Z h : ℕ) (r : ℤ) (i : ℕ) := (Z >>> (24*(h*r.toNat+i))) % 16777216
def endpoint (h : ℕ) (r : ℤ) (i : ℕ) := R h i (tile h r i).2
def mass (h Z : ℕ) (l r : ℤ) : ℕ → ℕ
  | 0 => 0
  | i+1 => mass h Z l r i + (if legal h l r i then readWeight Z h r i else 0)
def safe (h Z : ℕ) (l r : ℤ) (v : ℕ) : Prop :=
  if r=size h then denom ≤ v else mass h Z l r h ≤ 4*v
instance (h Z : ℕ) (l r : ℤ) (v : ℕ) : Decidable (safe h Z l r v) := by
  unfold safe;split <;>infer_instance
def check (h Z : ℕ) :=
  safe h Z (-1) 0 280000 ∧ ∀ n : Fin (2^h), ∀ i : Fin h,
    safe h Z n.val (endpoint h n.val i.val) (readWeight Z h n.val i.val)
instance (h Z : ℕ) : Decidable (check h Z) := by unfold check;infer_instance
variable {h Z : ℕ} (ok : check h Z)
theorem levelLen (h m : ℕ) (l r : ℤ) :
    (routes h h (m+1) l r).length =
      ((List.range h).map (fun i => if legal h l r i then
        (routes h h m r (endpoint h r i)).length else 0)).sum := by
  rw [routes,List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro i _
  split <;> simp [endpoint, *]
include ok in
theorem routeMass (m : ℕ) (l r : ℤ) (v : ℕ) (lo : 0 ≤ r) (hi : r ≤ size h) (a : safe h Z l r v) :
    (routes h h m l r).length * denom ≤ 4^m*v := by
  induction m generalizing l r v with
  | zero =>
    by_cases e : r=size h
    · simpa [routes,e] using (show denom ≤ v by simpa [safe,e] using a)
    simp [routes,e]
  | succ m ih =>
    rw [levelLen h m l r]
    by_cases e : r=size h
    · have n (i : ℕ) : ¬legal h l r i := fun g => (not_lt.mpr
        ((show R h i (tile h r i).2 ≤ size h from min_le_left _ _).trans e.ge)) g.2.2
      simp [n]
    have upper : r.toNat < 2^h := by
      have b : size h=((2^h:ℕ):ℤ) := by simp [size]
      omega
    have c (n : ℕ) (u : n ≤ h) :
        ((List.range n).map (fun i => if legal h l r i then
          (routes h h m r (endpoint h r i)).length else 0)).sum*denom ≤ 4^m*mass h Z l r n := by
      induction n with
      | zero => simp [mass]
      | succ n ih' =>
        rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
          Nat.add_mul,mass,Nat.mul_add]
        refine Nat.add_le_add (ih' (by omega)) ?_
        split
        · rename_i g
          have s := ok.2 ⟨r.toNat,upper⟩ ⟨n,u⟩
          simp only [Int.toNat_of_nonneg lo] at s
          exact ih _ _ _ (lo.trans (le_of_lt g.2.2)) (min_le_left ..) s
        simp
    have k : mass h Z l r h ≤ 4*v := by simpa [safe,e] using a
    rw [pow_succ,Nat.mul_assoc]
    exact (c h le_rfl).trans (Nat.mul_le_mul_left _ k)
#print axioms routeMass
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
