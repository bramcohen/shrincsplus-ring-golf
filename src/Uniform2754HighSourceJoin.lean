import Uniform2754HighSourceDot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
open Finset
noncomputable section
set_option maxHeartbeats 2600000
section
section
abbrev Stream := ℕ → ℕ → Finset Entry
abbrev Grid := ℕ → ℕ → ℕ → ℕ → ℚ
structure Grant where
  idle : ℚ
  B : ℚ
  C : ℚ
  D : ℚ

def Grant.ok (x : Grant) := 0≤x.idle ∧ 0≤x.B ∧ 0≤x.C ∧ 0≤x.D
def packed (s : Stream) : Grid := fun h d => grid (s h d)
def term (P : Grid) (x : Grant) (h y i j l : ℕ) :=
  (x.idle * P h y i j + x.B * P (h+1) y (i+1) j + x.C * P (h+1) y i (j+1) +
    x.D * P h (y+1) i j * (y+1:ℕ)) * y.descFactorial l

def raw (s : Stream) (h y i j l : ℕ) :=
  ∑ a ∈ s h y, a.w * falling a.b a.c y i j l

theorem packedOrdinary (s : Stream) (h y i j l : ℕ) :
    packed s h y i j * y.descFactorial l = raw s h y i j l := by
  unfold packed grid raw factor falling
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  push_cast
  ring

theorem exactTerm (s : Stream) (x : Grant) (h y i j l : ℕ) :
    term (packed s) x h y i j l =
      x.idle * raw s h y i j l + x.B * raw s (h+1) y (i+1) j l +
      x.C * raw s (h+1) y i (j+1) l + x.D * raw s h (y+1) i j (l+1) := by
  simp only [←packedOrdinary,term,Nat.succ_descFactorial_succ]
  push_cast
  ring

def value (P : Grid) (x : Grant) (lag r f d : ℕ) :=
  ∑ z ∈ terms.toFinset, (triplePoly lag r (single z) : ℚ) *
    term P x (f+z.1+z.2.1) (d+z.2.2) z.1 z.2.1 z.2.2

theorem valueMono {P G : Grid} (x : Grant) (valid : x.ok) (lag r f d : ℕ)
    (le : ∀ h y i j, i+j ≤ 4 → P h y i j ≤ G h y i j) :
    value P x lag r f d ≤ value G x lag r f d := by
  unfold value
  apply sum_le_sum
  intro z m
  have u : z.1+z.2.1 ≤ 3 := by
    exact (by decide : ∀ a ∈ terms, a.1+a.2.1 ≤ 3) z (List.mem_toFinset.mp m)
  obtain ⟨a,b,c,e⟩ := valid
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold term
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (le _ _ _ _ (by omega)) a)
    (mul_le_mul_of_nonneg_left (le _ _ _ _ (by omega)) b))
    (mul_le_mul_of_nonneg_left (le _ _ _ _ (by omega)) c))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le _ _ _ _ (by omega)) e)
      (by positivity))
#print axioms exactTerm
#print axioms valueMono
end

section
def degreeThree (P : Grid) : Grid := fun h d i j =>
  if i+j ≤ 3 then P h d i j else
  match i,j with
  | 0,0 => P h d 0 0
  | a+1,0 => ((h-a:ℕ):ℚ)*P h d a 0
  | 0,b+1 => ((h-b:ℕ):ℚ)*P h d 0 b
  | a+1,b+1 => ((h-(a+b+1):ℕ):ℚ)*min (P h d a (b+1)) (P h d (a+1) b)

theorem degreeSafe (s : Stream) (ok : ∀ h d, fits (s h d) h)
    (x : Grant) (u : x.ok) (lag r f d : ℕ) :
    value (packed s) x lag r f d ≤ value (degreeThree (packed s)) x lag r f d := by
  apply valueMono x u lag r f d
  intro h y i j _
  unfold degreeThree
  split
  · exact le_rfl
  cases i with
  | zero =>
    cases j with
    | zero => exact le_rfl
    | succ b => simpa [packed] using (gridStep (ok h y) 0 b).2
  | succ a =>
    cases j with
    | zero => simpa [packed] using (gridStep (ok h y) a 0).1
    | succ b => exact compress (ok h y) a b

theorem noExtra (P : Grid) (x : Grant) (b : x.B=0) (c : x.C=0)
    (lag r f d : ℕ) : value (degreeThree P) x lag r f d = value P x lag r f d := by
  unfold value
  apply sum_congr rfl
  intro z m
  have u := (by decide : ∀ a ∈ terms, a.1+a.2.1 ≤ 3) z (List.mem_toFinset.mp m)
  simp only [term,b,c,zero_mul,add_zero]
  simp only [degreeThree,if_pos u]
#print axioms degreeSafe
#print axioms noExtra
end

def scale (r : ℚ) (P : Grid) : Grid := fun h d i j => r*P h d i j

theorem scaledValue (a : ℚ) (P : Grid) (x : Grant) (lag r f d : ℕ) :
    value (scale a P) x lag r f d = a * value P x lag r f d := by
  unfold value
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  unfold term scale
  ring

def mantissa (u v : ℕ) := (u+v-1)/v*v

theorem roundUp {u v : ℕ} (pos : 0<v) (sig : 4096*v ≤ u) :
    u ≤ mantissa u v ∧ 4096*mantissa u v ≤ 4097*u := by
  unfold mantissa
  have b := Nat.mod_add_div (u+v-1) v
  have m := Nat.mod_lt (u+v-1) pos
  rw [mul_comm v] at b
  omega

def factor13 : ℚ := 4097/4096
def transfer : ℚ := (100001/100000)*(1+1/2^14)*(1+1/2^22)

theorem roundingRoom :
    factor13^3*transfer ≤ (1025:ℚ)/1024 := by
  unfold factor13 transfer; decide +kernel

theorem scaleRoom {p q u : ℚ} (source : p ≤ factor13^3 * q)
    (leaf : q ≤ transfer * u) (positive : 0≤u) :
    p ≤ (1025:ℚ)/1024 * u := by
  have a : 0≤factor13 := by unfold factor13; decide +kernel
  refine source.trans ((mul_le_mul_of_nonneg_left leaf (pow_nonneg a 3)).trans ?_)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right roundingRoom positive
#print axioms roundUp
#print axioms scaleRoom
end

structure Query where
  lag : ℕ
  floorAge : ℕ
  total : ℕ
  extra : ℕ
  grant : Grant

def contract (u : Query) (p : ℕ → ℚ) (P : Grid) :=
  ∑ f ∈ range (u.total+1), p (f+u.extra) *
    ∑ d ∈ range (u.total-f+1),
      ((u.total-f).descFactorial d : ℚ) / 2048^d * value P u.grant u.lag u.floorAge f d

def valid (P : Grid) := ∀ h y i j, 0 ≤ P h y i j

theorem nonnegValue {P : Grid} (ok : valid P) {x : Grant} (hx : x.ok) (lag r f d : ℕ) :
    0 ≤ value P x lag r f d := by
  have a := valueMono (P:=fun _ _ _ _ => 0) x hx lag r f d (fun h y i j _ => ok h y i j)
  simpa [value,term] using a

theorem contractMono (u : Query) (hu : u.grant.ok) {p q : ℕ → ℚ} {P G : Grid}
    (pp : ∀ f, 0≤p f) (va : valid P) (pq : ∀ f, p f ≤ q f)
    (pg : ∀ h y i j, i+j≤4 → P h y i j ≤ G h y i j) :
    contract u p P ≤ contract u q G := by
  unfold contract
  apply sum_le_sum
  intro f _
  apply mul_le_mul (pq _)
  · apply sum_le_sum
    intro d _
    exact mul_le_mul_of_nonneg_left (valueMono u.grant hu _ _ _ _ pg) (by positivity)
  · exact sum_nonneg (fun d _ => mul_nonneg (by positivity) (nonnegValue va hu _ _ _ _))
  exact (pp _).trans (pq _)

theorem scaledContract (u : Query) (p : ℕ → ℚ) (P : Grid) (a b : ℚ) :
    contract u (fun i => a*p i) (scale b P) = (a*b)*contract u p P := by
  unfold contract
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  rw [mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro d _
  rw [scaledValue]
  ring

theorem roundedContract (u : Query) (hu : u.grant.ok) {p q : ℕ → ℚ} {P G : Grid}
    (pp : ∀ f, 0≤p f) (va : valid P)
    (pq : ∀ f, p f ≤ factor13*q f)
    (pg : ∀ h y i j, i+j≤4 → P h y i j ≤ factor13^2*G h y i j)
    {v : ℚ} (nv : 0≤v) (bound : contract u q G ≤ transfer*v) :
    contract u p P ≤ (1025:ℚ)/1024 * v := by
  apply scaleRoom _ bound nv
  have a := contractMono u hu (P:=P) (G:=scale (factor13^2) G) pp va pq pg
  rw [scaledContract,←pow_succ'] at a
  exact a
#print axioms roundedContract
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
