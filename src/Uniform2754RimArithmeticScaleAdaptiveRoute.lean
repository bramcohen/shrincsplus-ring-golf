import Uniform2754RimArithmeticScaleAdaptiveIdentity
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
open Pool
set_option maxHeartbeats 2400000

abbrev Endpoints := Hist (Cut × ℕ)
abbrev Pair := Hist ℕ × Endpoints

def address (z : Cut × ℕ) := 128 * (4 * (ascending z.1).1 + (ascending z.1).2) + z.2

def atIndex (g : Cut → ℕ → ℤ) (n : ℕ) := g (n/512,n/128%4) (n%128)

def expand (L : List Pair) : Hist ℕ :=
  L.flatMap fun p => p.1.flatMap fun d =>
    p.2.map fun z => (d.1 + address z.1, d.2*z.2)
def flatten (R : Endpoints) : Hist ℕ := R.map fun z => (address z.1,z.2)

def good (m : ℕ) (x : Cut × ℕ) :=
  decide (x.1.1 ≤ 3 ∧ x.1.2 ≤ 3 ∧ x.2 < m)
def valid (p : Pair) :=
  (p.1.all fun z => decide (z.1 < 64)) && (p.2.all fun z => good 64 z.1)

def volume (L : List Pair) :=
  (L.map fun p => mass p.1 * mass p.2).sum

def fingerprint (B : ℤ) (L : List Pair) :=
  (L.map fun p => (eval p.1 fun d => B^d) * (eval p.2 fun x => B^(address x))).sum

def verifyRoute (L : List Pair) (R : Endpoints) :=
  L.all valid && (R.all fun z => good 128 z.1 && decide (ascending z.1.1 = z.1.1)) &&
  decide (volume L + mass R < 262144) &&
  decide (fingerprint 262144 L = eval R (fun x => (262144 : ℤ)^address x))

private theorem flat {α : Type} (L : List α) (f : α → Hist ℕ) (g : Seq) :
    eval (L.flatMap f) g = (L.map fun k => eval (f k) g).sum := by
  induction L <;> simp_all [eval_append,eval_nil]

private theorem abs_flat {α : Type} (L : List α) (f : α → Hist ℕ) :
    mass (L.flatMap f) = (L.map fun k => mass (f k)).sum := by
  induction L <;> simp_all [mass]

theorem mass_expand (L : List Pair) : mass (expand L) = volume L := by
  simp only [expand,volume,abs_flat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  have e (d : ℕ × ℤ) : mass (p.2.map fun z => (d.1 + address z.1, d.2*z.2)) =
      |d.2| * mass p.2 := by
    induction p.2 with
    | nil => simp [mass]
    | cons z l ih =>
      simp only [mass,List.map_cons,List.sum_cons,abs_mul,mul_add] at *
      rw [ih]
  simp only [e]
  induction p.1 with
  | nil => simp [mass]
  | cons z l ih =>
    simp only [mass,List.map_cons,List.sum_cons,add_mul] at *
    rw [ih]

theorem eval_expand (L : List Pair) (g : Seq) :
    eval (expand L) g =
      (L.map fun p => eval p.1 (fun d => eval p.2 fun z => g (d + address z))).sum := by
  simp only [expand,flat]
  simp only [Pool.eval,List.map_map,Function.comp_def,mul_assoc]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  induction p.2 with
  | nil => simp
  | cons z l ih =>
    simp only [List.map_cons,List.sum_cons,mul_add] at *
    rw [ih]

theorem eval_fingerprint (B : ℤ) (L : List Pair) :
    eval (expand L) (fun k => B^k) = fingerprint B L := by
  simp only [eval_expand,fingerprint,pow_add,eval_left,eval_right]

private theorem coordinate (d m : ℕ) (x : Cut × ℕ) (h : good m x = true)
    (hd : d + m ≤ 128) :
    d + address x ≤ 2047 ∧ ∀ g, atIndex g (d + address x) = g (ascending x.1) (d + x.2) := by
  have hv : (ascending x.1).1 ≤ 3 ∧ (ascending x.1).2 ≤ 3 ∧ x.2 < m := by
    have a := of_decide_eq_true h
    unfold ascending
    split
    · exact a
    · exact ⟨a.2.1,a.1,a.2.2⟩
  unfold address
  generalize ascending x.1 = u at *
  constructor
  · omega
  · intro g
    unfold atIndex
    congr 1
    · ext <;> simp only <;> omega
    · omega

theorem route_sound (L : List Pair) (R : Endpoints) (ok : verifyRoute L R = true)
    (g : Cut → ℕ → ℤ) :
    (L.map fun p => eval p.1 (fun d => eval p.2 fun z => g (ascending z.1) (d+z.2))).sum =
    eval R fun z => g z.1 z.2 := by
  simp only [verifyRoute,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hl,hr⟩,bd⟩,eq⟩ := ok
  have e (p : Pair) (hp : p ∈ L) (d : ℕ × ℤ) (hd : d ∈ p.1)
      (z : (Cut × ℕ) × ℤ) (hz : z ∈ p.2) :
      d.1 + address z.1 ≤ 2047 ∧ ∀ f, atIndex f (d.1 + address z.1) =
        f (ascending z.1.1) (d.1+z.1.2) := by
    have h := List.all_eq_true.mp hl p hp
    simp only [valid,Bool.and_eq_true] at h
    have q : d.1 < 64 := of_decide_eq_true (List.all_eq_true.mp h.1 d hd)
    exact coordinate _ 64 _ (List.all_eq_true.mp h.2 z hz) (by omega)
  have f (z : (Cut × ℕ) × ℤ) (hz : z ∈ R) :
      address z.1 ≤ 2047 ∧ atIndex g (address z.1) = g z.1.1 z.1.2 := by
    have h := List.all_eq_true.mp hr z hz
    simp only [Bool.and_eq_true] at h
    have t := coordinate 0 128 _ h.1 (by decide)
    have s : ascending z.1.1 = z.1.1 := of_decide_eq_true h.2
    exact ⟨by simpa using t.1,by simpa only [zero_add,s] using t.2 g⟩
  have a : ∀ x ∈ expand L, x.1 ≤ 2047 := by
    intro x hx
    obtain ⟨p,hp,y⟩ := List.mem_flatMap.mp hx
    obtain ⟨d,hd,y⟩ := List.mem_flatMap.mp y
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp y
    exact (e p hp d hd z hz).1
  have b : ∀ x ∈ flatten R, x.1 ≤ 2047 := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact (f z hz).1
  have u := unique_hist 262144 2047 (expand L) (flatten R) a b (by decide)
    (by rw [mass_expand];simpa [flatten,mass,Function.comp_def] using bd)
    (by rw [eval_fingerprint];simpa [flatten,Pool.eval,Function.comp_def] using eq)
    (atIndex g)
  rw [eval_expand] at u
  apply Eq.trans _ (u.trans _)
  · apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    unfold Pool.eval
    apply congrArg List.sum
    apply List.map_congr_left
    intro d hd
    dsimp only
    apply congrArg (d.2 * ·)
    apply congrArg List.sum
    apply List.map_congr_left
    intro z hz
    rw [(e p hp d hd z hz).2 g]
  · simp only [Pool.eval,flatten,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z hz
    rw [(f z hz).2]

#print axioms route_sound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
