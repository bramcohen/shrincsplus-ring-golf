import HighMono
namespace Short2755.Primary.RootGame.HighTail.Scaled
open Windows Distinct CountCert Finset
open _root_.Short2755.Primary.Grid.Join.Measure
open Second
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def endpoints : List ℕ := [30,32,34,36,38,40,44,48,56,64,80,98]
def stop (n : ℕ) := (endpoints.find? (fun b => n ≤ b)).getD 98

theorem covers (n : ℕ) (lo : 29 ≤ n) (hi : n ≤ 98) : stop n ∈ endpoints ∧ n ≤ stop n := by
  exact (show ∀ m : Fin 99, 29 ≤ m.val → stop m.val ∈ endpoints ∧ m.val ≤ stop m.val
    by decide +kernel) ⟨n,by omega⟩ lo

def original (k n : ℕ) :=
  if n ≤ 40 then units k n / 4 else if n ≤ 64 then units k n else 2^142

-- Twice the desired per-endpoint multiplier.
def twice (k n : ℕ) : ℕ :=
  if n ≤ 32 then (if k=0 then 4 else if k=1 then 5 else 8)
  else if n ≤ 36 then (if k=0 then 5 else if k=1 then 6 else 12)
  else if n ≤ 40 then (if k=0 then 8 else if k=1 then 12 else 20)
  else 50

def point (k n : ℕ) := (twice k n * original k n) / 2

def tile (k n : ℕ) := if 29 ≤ n ∧ n ≤ 98 then point k (stop n) else 0

def grid [Data] (k : ℕ) : ℕ := sm 129 (fun j => wy 1 k j * tile k j)
def endTail [Data] (y : Nat) : ℚ := (Second.LD*36 : Nat)^99 / ((Nat.factorial 99 * Y y^99 : Nat) : ℚ)
def price [Data] := s3 (fun k => sh 1 k * ((grid k : ℚ)/2^320)) + endTail 1
def total (w : Row) := @price (Cap.rowData w)

theorem budget (w : Row) (hw : w ∈ tightTable) : total w ≤ (894/1000)*Cap.U w := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
#print axioms budget
end Short2755.Primary.RootGame.HighTail.Scaled

namespace Short2755.Primary.RootGame.HighTail.Scaled
open Windows Distinct CountCert Finset
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

open Second
def fraction (k : Fin 3) (j : ℕ) :=
  if j ≤ 128 then (tile k j:ℚ)/2^200 else 0

theorem middle (r : Row) (hr : r ∈ tightTable) (k : Fin 3)
    {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z) :
    single (rate V k) (fraction k) (2^40+r.cap) 0 ≤
      (@grid (Cap.rowData r) k:ℚ)/2^320 := by
  unfold grid
  rw [exactRange _ (fraction k) (fun j hj => by simp only [fraction,if_neg (not_le.mpr hj)]),convertSm,Nat.cast_sum,sum_div]
  apply sum_le_sum
  intro i hi
  rw [Nat.zero_add,fraction,if_pos (show i ≤ 128 from Nat.le_of_lt_succ (mem_range.mp hi))]
  refine (mul_le_mul_of_nonneg_right (massBound r hr k i (Nat.le_of_lt_succ (mem_range.mp hi)) hl hu)
    (by positivity : 0 ≤ (tile k i:ℚ)/2^200)).trans_eq ?_
  rw [mass,Nat.cast_mul]
  ring

theorem lastTail (r : Row) (hr : r ∈ tightTable) (k : Fin 3)
    {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z) :
    single (rate V k) (fun j => if 99 ≤ j then 1 else 0) (2^40+r.cap) 0 ≤
      @endTail (Cap.rowData r) 1 := by
  have ctl := (control hl hu k).1
  have z : (0:ℚ) < Zm := by decide +kernel
  have b : rate V k ≤ 36/(Zm:ℚ) := by
    have s : (slot k:ℚ) ≤ 36 := by fin_cases k <;> decide +kernel
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) z hl).trans (div_le_div_of_nonneg_right s z.le)
  have d : 2^40+r.cap = @Second.LD (Cap.rowData r) := by
    unfold Second.LD NW
    rw [(Cap.table r hr).1]
  apply (tail ctl.lo (ctl.hi.trans (by norm_num)) _ 99).trans
  rw [d]
  unfold endTail
  rw [show Y 1 = Zm by rfl]
  push_cast
  refine (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) ctl.lo)
      (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)) _) (by positivity)).trans_eq ?_
  rw [←mul_div_assoc,div_pow]
  ring

def bound (k : Fin 3) (j : ℕ) := fraction k j + if 99 ≤ j then 1 else 0
theorem boundPrice (r : Row) (hr : r ∈ tightTable) (k : Fin 3)
    {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z) :
    single (rate V k) (bound k) (2^40+r.cap) 0 ≤
      (@grid (Cap.rowData r) k:ℚ)/2^320 + @endTail (Cap.rowData r) 1 := by
  unfold bound
  rw [linear]
  exact add_le_add (middle r hr k hl hu) (lastTail r hr k hl hu)

open Grid.Join.CoverageSplit ShrincsGolfCandidate.CodeW
def checks (c : ℚ) : Prop :=
  ∀ k : Fin 3, ∀ n ∈ endpoints, hits (excess k) n [] ≤ c * ((point k n : ℚ)/2^200)

theorem sufficient {c : ℚ} (hc : 1 ≤ c) (test : checks c) (k : Fin 3) (n : ℕ) :
    hits (excess k) n [] ≤ c * bound k n := by
  have c0 : 0 ≤ c := by linarith
  unfold bound fraction
  by_cases h : 99 ≤ n
  · rw [if_pos h]
    rw [mul_add,mul_one]
    refine (large _ _ _).trans (hc.trans (le_add_of_nonneg_left (mul_nonneg c0 ?_)))
    split <;> positivity
  rw [if_pos (by omega : n ≤ 128),if_neg h,add_zero]
  by_cases low : n ≤ 28
  · rw [small _ _ _ (by simp [low])]
    positivity
  have e := covers n (by omega) (by omega)
  rw [tile,if_pos (by omega : 29 ≤ n ∧ n ≤ 98)]
  exact (Bands.increase k e.2).trans (test k _ e.1)

open FitsCert RateAudit
theorem combined (r : Row) (hr : r ∈ tightTable) (a : Bad) :
    mix a (fun k => single (rate (weight a) k) (bound k) (2^40+r.cap) 0) ≤ total r := by
  let f (k : Fin 3) := (@grid (Cap.rowData r) k:ℚ)/2^320
  let t := @endTail (Cap.rowData r) 1
  have hl : (Zm:ℚ) ≤ weight a := by exact_mod_cast (liveMass a).1
  have hu : (weight a:ℚ) ≤ Z := by exact_mod_cast (liveMass a).2
  refine le_trans (RootGame.mono (draw a) (g:=fun p => f (cls p)+t)
    (fun p => boundPrice r hr (cls p) hl hu)) ?_
  rw [RootGame.add,RootGame.const]
  change mix a f + t ≤ _
  rw [groupMix]
  have le := sum_le_sum (s:=univ) fun (k : Fin 3) _ =>
    mul_le_mul_of_nonneg_right (shareLe a k) (show 0 ≤ f k by unfold f; positivity)
  refine (add_le_add le (le_refl t)).trans_eq ?_
  rw [Fin.sum_univ_three]
  rfl
variable {I : Type} [Fintype I] (a : Bad) (g : P → List Choice → ℚ)
    (stream : P → I → List Choice)



theorem scaleSingle (p c : ℚ) (f : ℕ → ℚ) (n i : ℕ) :
    single p (fun n => c*f n) n i = c * single p f n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [single,single,ih,ih]
    ring

theorem folded {c : ℚ} (hc : 1 ≤ c) (r : Row) (hr : r ∈ tightTable) (μ : Law I)
    (h : ∀ p, μ.ev (fun i => g p (stream p i)) =
      single ((draw a).wt p) (fun n => hits (g p) n []) (2^40+r.cap) 0)
    (payload : ∀ p ∈ live a, ∀ n, hits (g p) n [] ≤ c * bound (cls p) n) :
    μ.ev (weighted a g stream) ≤ c * total r := by
  have hl : (Zm:ℚ) ≤ weight a := by exact_mod_cast (liveMass a).1
  have hu : (weight a:ℚ) ≤ Z := by exact_mod_cast (liveMass a).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (combined r hr a) (by linarith : 0 ≤ c))
  unfold weighted mix
  rw [Law.ev, Law.ev]
  simp only [Law.ev,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro p _
  have e : (∑ i, μ.wt i * ((draw a).wt p * g p (stream p i))) =
      (draw a).wt p * μ.ev (fun i => g p (stream p i)) := by
    rw [Law.ev,mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  rw [e,h,mul_left_comm c]
  by_cases mem : p ∈ live a
  · have e' : (draw a).wt p = rate (weight a) (cls p) := if_pos mem
    rw [e']
    have safe := (control hl hu (cls p)).1
    rw [← scaleSingle _ c]
    exact mul_le_mul_of_nonneg_left (monotone safe.lo (safe.hi.trans (by norm_num))
      (payload p mem) _ _) safe.lo
  · have z : (draw a).wt p = 0 := if_neg mem
    rw [z,zero_mul,zero_mul]
#print axioms folded
end
end Short2755.Primary.RootGame.HighTail.Scaled
