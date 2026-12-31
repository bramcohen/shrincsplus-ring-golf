import Mathlib.Tactic.Eval
import Uniform2752RetainedArithmetic
import Alias29ContactsSigned
import Uniform2752LargeFirstTariff
import Uniform2752InteriorBandSieveImagesFast
import Uniform2752LargeFirstAlphabet
import Uniform2752LargeFirstSlots
import Mathlib.Tactic.IntervalCases

/-! RetainedRankPacking2752. Group equal digit words before either
multiplicity sum. Use nonnegative polynomial coefficients to extract
the inclusive counts by division, then perform mask inversion. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

theorem peel (n B : ℕ) (p : ℕ → ℕ) :
    series (n+1) B p = p 0 + B * series n B (fun i => p (i+1)) := by
  unfold series
  rw [sum_range_succ',pow_zero,mul_one,add_comm,mul_sum]
  refine congrArg (p 0 + ·) (sum_congr rfl fun i _ => ?_)
  rw [pow_succ]
  ring

theorem linear (n B a b : ℕ) (p : ℕ → ℕ) :
    series (n+1) B (times p a b) =
      a * series (n+1) B p + B*b * series n B p := by
  rw [peel,peel n B p,times]
  simp only [series,times,add_mul,sum_add_distrib,mul_add,mul_sum]
  rw [← add_assoc]
  have eq₁ : (∑ i ∈ range n, B * (a * p (i+1) * B^i)) =
      ∑ i ∈ range n, a * (B * (p (i+1) * B^i)) := by
    exact sum_congr rfl fun i _ => by ring
  have eq₂ : (∑ i ∈ range n, B * (b * p i * B^i)) =
      ∑ i ∈ range n, B*b * (p i * B^i) := by
    exact sum_congr rfl fun i _ => by ring
  rw [eq₁,eq₂]

def factor (B : ℕ) (D : Miss) (r : List Run) :=
  coeff r D false + B * coeff r D true

def product (B : ℕ) (D : Miss) (rs : List (List Run)) :=
  (rs.map (factor B D)).prod

theorem row_product (B : ℕ) (D : Miss) (rs : List (List Run)) (n : ℕ)
    (hn : rs.length < n) : series n B (row D rs) = product B D rs := by
  induction rs generalizing n with
  | nil =>
    have pos : 0 < n := hn
    simp [series,row,product,ite_mul,pos]
  | cons r rs ih =>
    cases n with
    | zero => omega
    | succ n =>
      have lt : rs.length < n := Nat.lt_of_succ_lt_succ hn
      rw [row,Rank.layer,linear,ih _ (by omega),ih n lt]
      simp only [product,List.map_cons,List.prod_cons,factor]
      ring

def mix (B : ℕ) (D : Miss) (ts : List Target) :=
  (ts.map fun t => t.mult * product B D t.runs).sum

theorem aggregate_mix (B : ℕ) (D : Miss) (ts : List Target) (n : ℕ)
    (hn : ∀ t ∈ ts, t.runs.length < n) :
    series n B (aggregate ts D) = mix B D ts := by
  induction ts with
  | nil => simp [series,aggregate,mix]
  | cons t ts ih =>
    have e := row_product B D t.runs n (hn t (by simp))
    have f := ih (fun a ha => hn a (List.mem_cons_of_mem _ ha))
    have g : aggregate (t::ts) D = fun i => t.mult * row D t.runs i + aggregate ts D i := by
      funext i
      simp [aggregate]
    rw [g,show mix B D (t::ts) = t.mult * product B D t.runs + mix B D ts by simp [mix],
      ← e,← f]
    simp only [series,add_mul,sum_add_distrib,mul_sum,mul_assoc]

theorem extract_series (n B : ℕ) (p : ℕ → ℕ)
    (small : ∀ i < n, p i < B) (h : ℕ) (hh : h < n) :
    series n B p / B^h % B = p h := by
  induction h generalizing n p with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_zero,Nat.div_one,peel,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (small 0 hh)]
  | succ h ih =>
    cases n with
    | zero => omega
    | succ n =>
      have lt := small 0 (by omega)
      rw [pow_succ',← Nat.div_div_eq_div_mul,peel,Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt lt,zero_add]
      exact ih n (fun i => p (i+1)) (fun i hi => small (i+1) (by omega)) (by omega)

theorem extract_large (D : Miss) (ts : List Target) (h B : ℕ)
    (hb : mix 1 D ts < B) :
    mix B D ts / B^h % B = aggregate ts D h := by
  let n := h + (ts.map fun t => t.runs.length).sum + 1
  have hn : ∀ t ∈ ts, t.runs.length < n := by
    intro t ht
    have m : t.runs.length ∈ ts.map (fun t => t.runs.length) := List.mem_map_of_mem ht
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ m
    unfold n
    omega
  rw [← aggregate_mix B D ts n hn]
  refine extract_series _ _ _ ?_ h (by unfold n; omega)
  intro i hi
  refine lt_of_le_of_lt ?_ hb
  rw [← aggregate_mix 1 D ts n hn]
  simp only [series,one_pow,mul_one]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)

theorem extract_mix (D : Miss) (ts : List Target) (h : ℕ) :
    let B := mix 1 D ts + 1
    mix B D ts / B^h % B = aggregate ts D h := by
  exact extract_large D ts h _ (Nat.lt_succ_self _)

def merge (w : Letter) : List Letter → List Letter
  | [] => [w]
  | u :: us => if w.digits = u.digits then ⟨u.digits,w.mult+u.mult⟩ :: us
    else u :: merge w us

def grouped : List Letter → List Letter
  | [] => []
  | w :: ws => merge w (grouped ws)

def weight (ws : List Letter) (f : Digits → ℕ) :=
  (ws.map fun w => w.mult * f w.digits).sum

theorem weight_merge (w : Letter) (ws : List Letter) (f : Digits → ℕ) :
    weight (merge w ws) f = w.mult * f w.digits + weight ws f := by
  induction ws with
  | nil => simp [merge,weight]
  | cons u us ih =>
    by_cases h : w.digits = u.digits
    · simp [merge,h,weight,add_mul,add_assoc]
    · rw [merge,if_neg h]
      unfold weight at *
      rw [List.map_cons,List.sum_cons,ih]
      simp only [List.map_cons,List.sum_cons,add_left_comm]

theorem weight_grouped (ws : List Letter) (f : Digits → ℕ) :
    weight (grouped ws) f = weight ws f := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [grouped,weight_merge,ih]
    simp [weight]

theorem factor_append (B : ℕ) (D : Miss) (r s : List Run) :
    factor B D (r ++ s) = factor B D r + factor B D s := by
  simp only [factor,coeff,List.map_append,List.sum_append]
  ring

theorem coeff_scale (D : Miss) (b : Bool) (n : ℕ) (rs : List Run) :
    coeff (rs.map fun x => {x with mult := n*x.mult}) D b = n * coeff rs D b := by
  induction rs with
  | nil => simp [coeff]
  | cons x xs ih =>
    unfold coeff at *
    simp only [List.map_cons,List.sum_cons,ih,mul_add,mul_ite,mul_zero]

theorem factor_letter (B : ℕ) (D : Miss) (r : ℕ) (t : Digits) (w : Letter) :
    factor B D (branch r t w) = w.mult * factor B D (branch r t ⟨w.digits,1⟩) := by
  simp only [factor,branch,coeff_scale]
  ring

theorem factor_helpers (B : ℕ) (D : Miss) (ws : List Letter) (t : Digits) (r : ℕ) :
    factor B D (helpers ws t r) =
      weight ws (fun y => factor B D (branch r t ⟨y,1⟩)) := by
  induction ws with
  | nil => simp [helpers,factor,coeff,weight]
  | cons w ws ih =>
    unfold helpers at *
    rw [List.flatMap_cons,factor_append,ih,factor_letter B D r t w]
    simp [weight]

def form (B : ℕ) (D : Miss) (ws : List Letter) (t : Digits) (r : ℕ) :=
  weight (grouped ws) (fun y => factor B D (branch r t ⟨y,1⟩))

theorem form_eq (B : ℕ) (D : Miss) (ws : List Letter) (t : Digits) (r : ℕ) :
    form B D ws t r = factor B D (helpers ws t r) := by
  rw [form,weight_grouped,factor_helpers]

theorem form_sum (B : ℕ) (D : Miss) (ws : List Letter) (t : Digits) (is : List (Fin 4)) :
    (is.map fun a => form B D ws t (a.val+1)).sum =
      factor B D (is.flatMap fun a => helpers ws t (a.val+1)) := by
  induction is with
  | nil => simp [factor,coeff]
  | cons a is ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,factor_append,form_eq,ih]

def positions (S : Miss) := (List.finRange 4).filter fun i => decide (i ∈ S)

theorem positions_perm (S : Miss) : (positions S).Perm S.toList := by
  have nd : (positions S).Nodup := (List.nodup_finRange _).filter _
  exact (List.perm_ext_iff_of_nodup nd (nodup_toList _)).mpr (by simp [positions])

def evaluate (B : ℕ) (D : Miss) (ws : List Letter) (S : Miss)
    (f : Option (Fin 4)) (c m : ℕ) (t : Digits) :=
  (form B D ws t 0)^c * ((positions S).map fun a => form B D ws t (a.val+1)).sum ^ m *
    (f.toList.map fun a => form B D ws t (a.val+1)).prod

theorem evaluate_eq (B : ℕ) (D : Miss) (ws : List Letter) (S : Miss)
    (f : Option (Fin 4)) (c m : ℕ) (t : Letter) :
    evaluate B D ws S f c m t.digits = product B D (blocks ws S f c m t).runs := by
  have eq := ((positions_perm S).map (fun a => form B D ws t.digits (a.val+1))).sum_eq
  rw [evaluate,eq,form_sum]
  simp only [product,blocks,List.map_append,List.prod_append,List.map_replicate,
    List.prod_replicate,List.map_map,Function.comp_def,form_eq]

def polynomial (B : ℕ) (D : Miss) (ws : List Letter) (S : Miss)
    (f : Option (Fin 4)) (c m : ℕ) :=
  weight (grouped ws) (evaluate B D ws S f c m)

theorem polynomial_eq (B : ℕ) (D : Miss) (ws : List Letter) (S : Miss)
    (f : Option (Fin 4)) (c m : ℕ) :
    polynomial B D ws S f c m = mix B D (ws.map (blocks ws S f c m)) := by
  rw [polynomial,weight_grouped]
  unfold weight mix
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  change t.mult * evaluate B D ws S f c m t.digits =
    t.mult * product B D (blocks ws S f c m t).runs
  rw [evaluate_eq]

def inclusive (ws : List Letter) (S : Miss) (f : Option (Fin 4)) (c m h : ℕ) (D : Miss) :=
  let B := polynomial 1 D ws S f c m + 1
  polynomial B D ws S f c m / B^h % B

theorem inclusive_eq (ws : List Letter) (S : Miss) (f : Option (Fin 4)) (c m h : ℕ) (D : Miss) :
    inclusive ws S f c m h D = aggregate (ws.map (blocks ws S f c m)) D h := by
  simp only [inclusive,polynomial_eq]
  exact extract_mix D _ h

def count (z : Fin 11) (S : Miss) (f : Option (Fin 4)) (c h : Fin 34) (m : ℕ) :=
  Masks.unpack (inclusive (alphabet z) S f c.val m h.val) [0,1,2,3]

theorem count_table (z : Fin 11) (S : Miss) (price : Fin 8 → ℕ) (f : Option (Fin 4))
    (c h : Fin 34) (m : ℕ) :
    count z S f c h m = (table z S price).count f c h m := by
  unfold count
  have eq : inclusive (alphabet z) S f c.val m h.val =
      fun D => aggregate ((alphabet z).map (blocks (alphabet z) S f c.val m)) D h.val :=
    funext (inclusive_eq _ _ _ _ _ _)
  rw [eq]
  rfl

def ceiling (a d : ℕ) := (a * 2^320 + (d-1)) / d

theorem ceiling_upper (z : Fin 11) (S : Miss) (price : Fin 8 → ℕ) (f : Option (Fin 4))
    (c h : Fin 34) (m : ℕ) (D : Miss) :
    let a := count z S f c h (m - must f) D
    let d := denominator (Paths.radix z.val) c.val m f
    (((table z S price).count f c h (m - must f) D : ℕ) : ℚ) / d ≤
      (ceiling a d : ℚ) / 2^320 := by
  dsimp only
  rw [count_table z S price]
  have hp := (Paths.limits z.val).1
  exact roundLaw_ge _ _ (by unfold denominator; positivity)

theorem payment (z : Fin 11) (S : Miss) (price : Fin 8 → ℕ) (f : Option (Fin 4))
    (i h : SweepMatrix.FirstState) (m : Fin 15) (D : Miss) :
    let L := table z S price
    let a := count z S f i.1 h.1 (m.val - must f) D
    let d := denominator (Paths.radix z.val) i.1.val m.val f
    L.pay f i h m D =
      if L.feasible f i h m then
        (((price i.2 - i.1.val).descFactorial (m.val - must f) : ℕ) : ℚ) *
          ((ceiling a d : ℚ) / 2^320)
      else 0 := by
  dsimp only
  rw [count_table z S price]
  have words : (table z S price).words = Paths.radix z.val := alphabet_size z
  rw [Law.pay,words]
  rfl

theorem unpack_le (raw : Miss → ℕ) (is : List (Fin 4)) (D : Miss) :
    Masks.unpack raw is D ≤ raw D := by
  induction is with
  | nil => exact le_rfl
  | cons i is ih =>
    rw [Masks.unpack]
    split
    · exact ih
    · exact (Nat.sub_le _ _).trans ih

theorem factor_le (D : Miss) (rs : List Run) :
    factor 1 D rs ≤ (rs.map Run.mult).sum := by
  induction rs with
  | nil => simp [factor,coeff]
  | cons x xs ih =>
    change factor 1 D ([x] ++ xs) ≤ _
    rw [factor_append,List.map_cons,List.sum_cons]
    refine Nat.add_le_add ?_ ih
    cases e : x.carry <;> by_cases h : D ⊆ x.miss <;> simp [factor,coeff,e,h]

theorem branch_mass (t y : Digits) (r : ℕ) (hr : r ≤ 4) :
    ((branch r t ⟨y,1⟩).map Run.mult).sum = 16 := by
  interval_cases r <;> rfl

theorem weight_bound (ws : List Letter) (f : Digits → ℕ) (a : ℕ) (hf : ∀ d, f d ≤ a) :
    weight ws f ≤ (ws.map Letter.mult).sum * a := by
  induction ws with
  | nil => simp [weight]
  | cons w ws ih =>
    unfold weight at *
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hf _)) ih

theorem form_le (D : Miss) (ws : List Letter) (t : Digits) (r : ℕ) (hr : r ≤ 4) :
    form 1 D ws t r ≤ (ws.map Letter.mult).sum * 16 := by
  rw [form,weight_grouped]
  refine weight_bound _ _ _ fun y => ?_
  exact (factor_le _ _).trans_eq (branch_mass t y r hr)

theorem arrivals_le (D : Miss) (ws : List Letter) (t : Digits) (S : Miss) :
    ((positions S).map fun a => form 1 D ws t (a.val+1)).sum ≤
      4 * ((ws.map Letter.mult).sum * 16) := by
  let N := (ws.map Letter.mult).sum * 16
  have aux (xs : List (Fin 4)) :
      (xs.map fun a => form 1 D ws t (a.val+1)).sum ≤ xs.length * N := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih (form_le _ _ _ _ x.isLt)
  have len : (positions S).length ≤ 4 := by
    rw [(positions_perm S).length_eq,length_toList]
    simpa using card_le_univ S
  exact (aux _).trans (Nat.mul_le_mul_right _ len)

theorem inclusive_mass (ws : List Letter) (S : Miss) (f : Option (Fin 4))
    (c m h : ℕ) (D : Miss) :
    inclusive ws S f c m h D ≤ polynomial 1 D ws S f c m := by
  rw [inclusive]
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))

theorem evaluate_le (D : Miss) (ws : List Letter) (S : Miss) (f : Option (Fin 4))
    (c m : ℕ) (t : Digits) :
    let n := (ws.map Letter.mult).sum
    evaluate 1 D ws S f c m t ≤ (16*n)^(c+(m+must f)) * 4^m := by
  intro n
  have first : form 1 D ws t 0 ≤ 16*n := (form_le D ws t 0 (by decide)).trans_eq (mul_comm _ _)
  have other : ((positions S).map fun a => form 1 D ws t (a.val+1)).sum ≤ 4*(16*n) := by
    rw [mul_comm 16 n]
    exact arrivals_le _ _ _ _
  have last : (f.toList.map fun a => form 1 D ws t (a.val+1)).prod ≤ (16*n)^must f := by
    cases f with
    | none => simp [must]
    | some a =>
      simp only [Option.toList_some,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        mul_one,must,Option.isSome_some,if_true,pow_one]
      exact (form_le D ws t _ a.isLt).trans_eq (mul_comm _ _)
  unfold evaluate
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left first c)
    (Nat.pow_le_pow_left other m)) last).trans_eq ?_
  rw [mul_pow 4 (16*n) m,pow_add,pow_add]
  exact (show ∀ a b c d : ℕ, a * (b*c) * d = a * (c*d) * b by intros; ring) _ _ _ _

theorem count_le (z : Fin 11) (S : Miss) (f : Option (Fin 4)) (c h : Fin 34) (m : ℕ) (D : Miss) :
    let n := Paths.radix z.val
    count z S f c h m D ≤ n * (16*n)^(c.val+(m+must f)) * 4^m := by
  intro n
  unfold count
  refine (unpack_le _ _ _).trans ((inclusive_mass _ _ _ _ _ _ _).trans ?_)
  rw [polynomial,weight_grouped]
  refine (weight_bound _ _ _ (evaluate_le D (alphabet z) S f c.val m)).trans_eq ?_
  rw [alphabet_size,mul_assoc]

def cap (m : ℕ) := ceiling (4^m) (4096^m * m.factorial)

theorem ceiling_le (v w a d : ℕ) (hw : 0 < w) (hd : 0 < d) (h : v ≤ w*a) :
    ceiling v (w*d) ≤ ceiling a d := by
  have eq : a * 2^320 ≤ ceiling a d * d := by
    have r := Nat.mod_lt (a * 2^320 + (d-1)) hd
    have e := Nat.mod_add_div (a * 2^320 + (d-1)) d
    rw [Nat.mul_comm d] at e
    unfold ceiling
    omega
  have le : v * 2^320 ≤ ceiling a d * (w*d) := by
    calc
      _ ≤ (w*a) * 2^320 := Nat.mul_le_mul_right _ h
      _ = w * (a * 2^320) := Nat.mul_assoc _ _ _
      _ ≤ w * (ceiling a d * d) := Nat.mul_le_mul_left _ eq
      _ = _ := by ring
  apply Nat.le_of_lt_succ
  change (v * 2^320 + (w*d-1)) / (w*d) < _
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hw hd),Nat.succ_mul]
  have := Nat.mul_pos hw hd
  omega

def numerator (z : Fin 11) (S : Miss) (f : Option (Fin 4)) (c h : Fin 34) (m : ℕ) (D : Miss) :=
  ceiling (count z S f c h m D) (denominator (Paths.radix z.val) c.val (m+must f) f)

theorem numerator_le (z : Fin 11) (S : Miss) (f : Option (Fin 4)) (c h : Fin 34) (m : ℕ)
    (D : Miss) : numerator z S f c h m D ≤ cap m := by
  unfold numerator denominator cap
  rw [Nat.add_sub_cancel,mul_assoc _ (4096^m)]
  have hn := (Paths.limits z.val).1
  exact ceiling_le _ _ _ _ (by positivity) (by positivity) (count_le _ _ _ _ _ _ _)

theorem cap_sum : (∑ m ∈ range 15, 2048^m * cap m) < 2^328 := by decide +kernel

def lane (z : Fin 11) (S : Miss) (f : Option (Fin 4)) (c h : Fin 34) (p : ℕ)
    (A : Finset ℕ) (D : Miss) :=
  ∑ m ∈ A, (p - c.val).descFactorial m * numerator z S f c h m D

theorem lane_lt (z : Fin 11) (S : Miss) (f : Option (Fin 4)) (c h : Fin 34) (p : ℕ)
    (A : Finset ℕ) (hp : p ≤ 2048) (ha : A ⊆ range 15) (D : Miss) :
    lane z S f c h p A D < 2^328 := by
  refine lt_of_le_of_lt ?_ cap_sum
  unfold lane
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => Nat.zero_le _))
  refine sum_le_sum fun m _ => Nat.mul_le_mul ?_ (numerator_le _ _ _ _ _ _ _)
  exact (Nat.descFactorial_le_pow ..).trans
    (Nat.pow_le_pow_left ((Nat.sub_le p c.val).trans hp) m)

def bundle (z : Fin 11) (S : Miss) (f : Option (Fin 4)) (c h : Fin 34) (p : ℕ)
    (A : Finset ℕ) (D : ℕ → Miss) :=
  ∑ m ∈ A, (p - c.val).descFactorial m *
    series 16 (2^328) (fun i => numerator z S f c h m (D i))

theorem bundle_digit (z : Fin 11) (S : Miss) (f : Option (Fin 4)) (c h : Fin 34) (p : ℕ)
    (A : Finset ℕ) (hp : p ≤ 2048) (ha : A ⊆ range 15) (D : ℕ → Miss) (i : ℕ) (hi : i < 16) :
    bundle z S f c h p A D / (2^328)^i % (2^328) = lane z S f c h p A (D i) := by
  have eq : bundle z S f c h p A D =
      series 16 (2^328) (fun j => lane z S f c h p A (D j)) := by
    simp only [bundle,series,lane,mul_sum,sum_mul,mul_assoc]
    exact sum_comm
  rw [eq]
  exact extract_series _ _ _ (fun j _ => lane_lt _ _ _ _ _ _ _ hp ha (D j)) i hi

open SweepMatrix

def amounts (L : Law) (f : Option (Fin 4)) (i h : FirstState) (A : Finset (Fin 15)) :=
  (A.filter (L.feasible f i h)).image (fun m => m.val - must f)

theorem amounts_range (L : Law) (f : Option (Fin 4)) (i h : FirstState) (A : Finset (Fin 15)) :
    amounts L f i h A ⊆ range 15 := by
  intro k hk
  obtain ⟨m,_,rfl⟩ := mem_image.mp hk
  exact mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) m.isLt)

def cost (z : Fin 11) (S : Miss) (price : Fin 8 → ℕ) (i h : FirstState)
    (A : Finset (Fin 15)) (f : Option (Fin 4)) (D : Miss) : ℚ :=
  (lane z S f i.1 h.1 (price i.2) (amounts (table z S price) f i h A) D : ℚ) / 2^320

theorem cost_sum (z : Fin 11) (S : Miss) (price : Fin 8 → ℕ) (i h : FirstState)
    (A : Finset (Fin 15)) (f : Option (Fin 4)) (D : Miss) :
    cost z S price i h A f D = ∑ m ∈ A, (table z S price).pay f i h m D := by
  let L := table z S price
  let U := A.filter (L.feasible f i h)
  have inj : Set.InjOn (fun m : Fin 15 => m.val - must f) (↑U : Set (Fin 15)) := by
    intro m hm n hn e
    have a : must f ≤ m.val := (mem_filter.mp hm).2.1
    have b : must f ≤ n.val := (mem_filter.mp hn).2.1
    apply Fin.ext
    dsimp only at e
    omega
  have keep : (∑ m ∈ A, L.pay f i h m D) = ∑ m ∈ U, L.pay f i h m D := by
    unfold U
    rw [sum_filter]
    refine sum_congr rfl fun m _ => ?_
    by_cases ok : L.feasible f i h m <;> simp [Law.pay,ok]
  change _ = ∑ m ∈ A, L.pay f i h m D
  rw [keep,cost,lane,amounts,sum_image inj,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun m hm => ?_
  have ok : L.feasible f i h m := (mem_filter.mp hm).2
  change _ = (table z S price).pay f i h m D
  rw [payment]
  rw [if_pos ok,Nat.cast_mul,numerator,Nat.sub_add_cancel ok.1,mul_div_assoc]

theorem bundle_cost (z : Fin 11) (S : Miss) (price : Fin 8 → ℕ) (i h : FirstState)
    (A : Finset (Fin 15)) (f : Option (Fin 4)) (D : ℕ → Miss) (j : ℕ) (hj : j < 16)
    (hp : price i.2 ≤ 2048) :
    let M := bundle z S f i.1 h.1 (price i.2) (amounts (table z S price) f i h A) D
    (((M / (2^328)^j % (2^328) : ℕ) : ℚ) / 2^320) =
      ∑ m ∈ A, (table z S price).pay f i h m (D j) := by
  dsimp only
  rw [bundle_digit _ _ _ _ _ _ _ hp (amounts_range ..) _ _ hj,← cost_sum]
  rfl

theorem plain (s : Slots) (j : ℕ) (z : Fin 11) (S : Miss) (price : Fin 8 → ℕ)
    (law : s.law = table z S price) (i h : FirstState) (A : Finset (Fin 15)) :
    (∑ m ∈ A, (s.ordinary j z).pay i h m) =
      ∑ D : Miss, if Slots.pass j z D i h then
        cost z S price i h A none D * s.weight D else 0 := by
  simp only [Slots.ordinary,law,cost_sum]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  by_cases ok : Slots.pass j z D i h <;> simp [ok,sum_mul]

theorem modified (s : Slots) (j : ℕ) (z : Fin 11) (S : Miss) (price : Fin 8 → ℕ)
    (law : s.law = table z S price) (i h : FirstState) (A : Finset (Fin 15)) :
    (∑ m ∈ A, (s.modified j z).pay i h m) =
      ∑ D : Miss, if Slots.pass j z D i h then
        cost z S price i h A none D * s.freeWeight D +
          ∑ a ∈ S, s.force a * (cost z S price i h A (some a) D * s.weight D)
      else 0 := by
  simp only [Slots.modified,law,cost_sum]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  by_cases ok : Slots.pass j z D i h
  · simp only [if_pos ok,sum_add_distrib,sum_mul,mul_sum]
    exact congrArg (_ + ·) sum_comm
  · simp [ok]

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed
open Finset Uniform2752InteriorBandSievePacked Uniform2752InteriorBandSieveImagesFast
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

def ones (n : ℕ) := (65536^n - 1) / 65535

def threshold (n x t : ℕ) :=
  (((15+t) * ones n - (x &&& (15 * ones n))) &&& (16 * ones n))

def below (n x a b c d : ℕ) :=
  ((threshold n x a &&& threshold n (x / 16) b &&&
    threshold n (x / 256) c &&& threshold n (x / 4096) d) % 65535) / 16

theorem ones_eq (n : ℕ) : ones n = packR 16 (fun _ => 1) n := by
  have h : 65536^n = 1 + 65535 * packR 16 (fun _ => 1) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ,ih,packR]
      norm_num
      ring
  rw [ones,h,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide)]

def low (x i : ℕ) := x / 65536^i % 16

theorem nibble (n x : ℕ) :
    x &&& (15 * ones n) = packR 16 (low x) n := by
  induction n generalizing x with
  | zero => simp [ones,packR]
  | succ n ih =>
    have eq : 15 * ones (n+1) = 15 + 2^16 * (15 * ones n) := by
      rw [ones_eq,ones_eq,packR]
      ring
    have hd : x = x % 65536 + 2^16 * (x / 65536) := (Nat.mod_add_div _ _).symm
    rw [eq]
    conv => lhs; lhs; rw [hd]
    rw [land_split 16 (x % 65536) (x / 65536) 15 (15 * ones n) (Nat.mod_lt x (by decide)) (by decide),ih,packR]
    have lo : (x % 65536) &&& 15 = low x 0 := by
      rw [show 15 = 2^4-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
      simp only [low,pow_zero,Nat.div_one]
      omega
    rw [lo]
    refine congrArg (low x 0 + ·) (congrArg (2^16 * ·) ?_)
    apply packR_congr
    intro i _
    simp only [low,Nat.div_div_eq_div_mul,pow_succ']

theorem less_test (t y : ℕ) (ht : t ≤ 16) (hy : y < 16) :
    (15+t-y) &&& 16 = if y < t then 16 else 0 := by
  have eq (u : ℕ) (hu : u < 32) : u &&& 16 = if 16 ≤ u then 16 else 0 := by
    interval_cases u <;> decide
  rw [eq _ (by omega),if_congr (show 16 ≤ 15+t-y ↔ y < t by omega) rfl rfl]

theorem threshold_eq (n x t : ℕ) (ht : t ≤ 16) :
    threshold n x t = packR 16 (fun i => if low x i < t then 16 else 0) n := by
  have hb (i : ℕ) : low x i < 16 := Nat.mod_lt _ (by decide)
  have same (a : ℕ) : a * ones n = packR 16 (fun _ => a) n := by
    rw [ones_eq,← packR_mul]
    simp
  have diff : (15+t) * ones n - (x &&& (15 * ones n)) =
      packR 16 (fun i => 15+t-low x i) n := by
    rw [nibble,same]
    have eq : packR 16 (fun _ => 15+t) n =
        packR 16 (fun i => 15+t-low x i) n + packR 16 (low x) n := by
      rw [← packR_add]
      exact packR_congr _ _ _ _ fun i _ => (Nat.sub_add_cancel (by have := hb i; omega)).symm
    rw [eq,Nat.add_sub_cancel]
  rw [threshold,diff,same 16,land_packR]
  · exact packR_congr _ _ _ _ fun i _ => less_test _ _ ht (hb i)
  · intro i
    omega
  · exact fun _ => by decide

theorem pair_flags (n : ℕ) (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] :
    packR 16 (fun i => if p i then 16 else 0) n &&&
      packR 16 (fun i => if q i then 16 else 0) n =
    packR 16 (fun i => if p i ∧ q i then 16 else 0) n := by
  rw [land_packR]
  · apply packR_congr
    intro i _
    by_cases a : p i <;> by_cases b : q i <;> simp [a,b]
  · intro i; split <;> decide
  · intro i; split <;> decide

theorem count_flags (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (hn : n ≤ 2048) :
    packR 16 (fun i => if p i then 16 else 0) n % 65535 / 16 =
      ∑ i ∈ range n, if p i then 1 else 0 := by
  let f := fun i => if p i then 16 else 0
  have rem (g : ℕ → ℕ) (k : ℕ) :
      packR 16 g k % 65535 = (∑ i ∈ range k, g i) % 65535 := by
    induction k generalizing g with
    | zero => simp [packR]
    | succ k ih =>
      rw [packR,sum_range_succ',add_comm _ (g 0),Nat.add_mod,Nat.mul_mod,ih,
        show 2^16 % 65535 = 1 by decide,one_mul,Nat.mod_mod,Nat.mod_add_mod,Nat.add_mod_mod]
  have small : (∑ i ∈ range n, f i) < 65535 := by
    have b : (∑ i ∈ range n, f i) ≤ ∑ _ ∈ range n, 16 :=
      sum_le_sum fun i _ => by unfold f; split <;> decide
    simp only [sum_const,card_range,smul_eq_mul] at b
    omega
  rw [rem,Nat.mod_eq_of_lt small]
  have eq : (∑ i ∈ range n, f i) = 16 * (∑ i ∈ range n, if p i then 1 else 0) := by
    simp [f,mul_comm]
  rw [eq,Nat.mul_div_cancel_left _ (by decide)]

theorem below_eq (n x a b c d : ℕ) (hn : n ≤ 2048)
    (ha : a ≤ 16) (hb : b ≤ 16) (hc : c ≤ 16) (hd : d ≤ 16) :
    below n x a b c d = ∑ i ∈ range n,
      if (((low x i < a ∧ low (x / 16) i < b) ∧ low (x / 256) i < c) ∧
         low (x / 4096) i < d) then 1 else 0 := by
  rw [below,threshold_eq _ _ _ ha,threshold_eq _ _ _ hb,threshold_eq _ _ _ hc,
    threshold_eq _ _ _ hd,pair_flags,pair_flags,pair_flags,count_flags _ _ hn]

theorem digit_eq (z : Fin 11) (i : Fin (Paths.radix z.val)) (j : Fin 4) :
    (digitsAt z i j).val = low (Paths.lookup z.val / 16^j.val) i.val := by
  have idx : (4*z.val+j.val) % 4 = j.val := by omega
  simp only [digitsAt,Paths.digitAt,idx,_root_.Alias29.Alphabet.word,
    _root_.Alias29.Alphabet.digit,low,Nat.div_div_eq_div_mul,pow_mul]
  rw [Nat.mul_comm (16^j.val),← Nat.div_div_eq_div_mul]
  have p : (2:ℕ)^16 = 65536 := by decide
  rw [p]
  fin_cases j <;> norm_num <;> omega

def rectangular (z : Fin 11) (t : Fin 4 → ℕ) :=
  below (Paths.radix z.val) (Paths.lookup z.val) (t 0) (t 1) (t 2) (t 3)

theorem rectangular_eq (z : Fin 11) (t : Fin 4 → ℕ) (ht : ∀ i, t i ≤ 16) :
    rectangular z t = ∑ i : Fin (Paths.radix z.val),
      if ∀ j, (digitsAt z i j).val < t j then 1 else 0 := by
  rw [rectangular,below_eq _ _ _ _ _ _ (Paths.limits _).2 (ht _) (ht _) (ht _) (ht _),
    ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  refine if_congr ⟨?_,?_⟩ rfl rfl
  · rintro ⟨⟨⟨a,b⟩,c⟩,d⟩ j
    rw [digit_eq]
    fin_cases j
    · simpa using a
    · exact b
    · exact c
    · exact d
  · intro h
    simp only [digit_eq] at h
    exact ⟨⟨⟨by simpa using h 0,h 1⟩,h 2⟩,h 3⟩

def cut (D : Miss) (t : Digits) (r e : ℕ) (i : Fin 4) :=
  if i ∈ D ∧ r ≤ i.val ∧ i.val < e then (t i).val else 16

theorem cut_eq (z : Fin 11) (D : Miss) (t : Digits) (r e : ℕ) :
    rectangular z (cut D t r e) = ∑ i : Fin (Paths.radix z.val),
      if ∀ j ∈ D, r ≤ j.val → j.val < e → digitsAt z i j < t j then 1 else 0 := by
  rw [rectangular_eq _ _ fun i => by unfold cut; split <;> omega]
  apply sum_congr rfl
  intro i _
  refine if_congr ⟨?_,?_⟩ rfl rfl
  · intro h j hj hr he
    simpa [cut,hj,hr,he] using h j
  · intro h j
    unfold cut
    split
    · next a => exact h j a.1 a.2.1 a.2.2
    · exact Fin.isLt _

def exitCount (z : Fin 11) (D : Miss) (t : Digits) (r : ℕ) (d : Fin 4) :=
  if d ∈ D then 0 else 8 / 2^(d.val-r) * rectangular z (cut D t r d.val)

theorem exit_eq (z : Fin 11) (D : Miss) (t : Digits) (r : ℕ) (d : Fin 4) (hd : r ≤ d.val) :
    exitCount z D t r d = ∑ i : Fin (Paths.radix z.val),
      if D ⊆ (stops r t (digitsAt z i) d).miss then 8 / 2^(d.val-r) else 0 := by
  rw [exitCount,cut_eq]
  simp only [stop_test _ _ _ _ _ hd]
  by_cases h : d ∈ D
  · simp [h]
  · simp [h,mul_comm]

def fastForm (B : ℕ) (D : Miss) (z : Fin 11) (t : Digits) (r : ℕ) :=
  (((List.finRange 4).filter fun d => r ≤ d.val).map (exitCount z D t r)).sum +
    B * (2^r * rectangular z (cut D t r 4))

theorem stay_eq (z : Fin 11) (D : Miss) (t : Digits) (r : ℕ) :
    2^r * rectangular z (cut D t r 4) = ∑ i : Fin (Paths.radix z.val),
      if D ⊆ (stays r t (digitsAt z i)).miss then 2^r else 0 := by
  rw [cut_eq,mul_sum]
  apply sum_congr rfl
  intro i _
  simp [stay_test,mul_ite]

theorem branch_eq (B : ℕ) (D : Miss) (t y : Digits) (r : ℕ) :
    factor B D (branch r t ⟨y,1⟩) =
      (((List.finRange 4).filter fun d => r ≤ d.val).map fun d =>
        if D ⊆ (stops r t y d).miss then 8 / 2^(d.val-r) else 0).sum +
      B * (if D ⊆ (stays r t y).miss then 2^r else 0) := by
  simp [factor,branch,mul_ite,coeff,List.map_map,Function.comp_def,stops,stays]
  split_ifs <;> simp_all

theorem exits_eq (z : Fin 11) (D : Miss) (t : Digits) (r : ℕ) (ds : List (Fin 4))
    (hd : ∀ d ∈ ds, r ≤ d.val) :
    (ds.map (exitCount z D t r)).sum = ∑ i : Fin (Paths.radix z.val),
      (ds.map fun d => if D ⊆ (stops r t (digitsAt z i) d).miss
        then 8 / 2^(d.val-r) else 0).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    rw [exit_eq _ _ _ _ _ (hd d (by simp)),ih fun j hj => hd j (by simp [hj])]

theorem fastForm_eq (B : ℕ) (D : Miss) (z : Fin 11) (t : Digits) (r : ℕ) :
    fastForm B D z t r = form B D (alphabet z) t r := by
  rw [fastForm,stay_eq,exits_eq _ _ _ _ _ (fun d hd => of_decide_eq_true
    (List.mem_filter.mp hd).2),mul_sum,← sum_add_distrib,form,weight_grouped,weight,
    alphabet,List.map_ofFn,List.sum_ofFn]
  apply sum_congr rfl
  intro i _
  simp only [Function.comp_apply,letterAt,one_mul,branch_eq]
  congr! 5

def peelTargets (F : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => F (x%65536) + peelTargets F n (x/65536)

theorem peel_eq (F : ℕ → ℕ) (n x : ℕ) :
    peelTargets F n x = ∑ i ∈ range n, F (_root_.Alias29.Alphabet.word x i) := by
  induction n generalizing x with
  | zero => simp [peelTargets]
  | succ n ih =>
    rw [peelTargets,ih,sum_range_succ',add_comm]
    congr 1
    · apply sum_congr rfl
      intro i _
      simp only [_root_.Alias29.Alphabet.word,Nat.div_div_eq_div_mul,
        mul_add,mul_one,pow_add,show (2:ℕ)^16 = 65536 by decide,mul_comm 65536]
    · simp [_root_.Alias29.Alphabet.word]

def wordDigits (x : ℕ) : Digits := fun j =>
  ⟨_root_.Alias29.Alphabet.digit x j.val,Nat.mod_lt _ (by decide : 0 < 16)⟩

theorem word_eq (z : Fin 11) (i : Fin (Paths.radix z.val)) :
    wordDigits (_root_.Alias29.Alphabet.word (Paths.lookup z.val) i.val) = digitsAt z i := by
  funext j
  have idx : (4*z.val+j.val) % 4 = j.val := by omega
  simp only [wordDigits,digitsAt,Paths.digitAt,idx]

def fastPolynomial (B : ℕ) (D : Miss) (z : Fin 11) (S : Miss)
    (f : Option (Fin 4)) (c m : ℕ) :=
  peelTargets (fun x =>
    let formAt := fastForm B D z (wordDigits x)
    formAt 0 ^ c * ((positions S).map fun a => formAt (a.val+1)).sum ^ m *
      (f.toList.map fun a => formAt (a.val+1)).prod)
    (Paths.radix z.val) (Paths.lookup z.val)

theorem fastPolynomial_eq (B : ℕ) (D : Miss) (z : Fin 11) (S : Miss)
    (f : Option (Fin 4)) (c m : ℕ) :
    fastPolynomial B D z S f c m = polynomial B D (alphabet z) S f c m := by
  rw [fastPolynomial,peel_eq,← Fin.sum_univ_eq_sum_range,polynomial,weight_grouped,weight,alphabet]
  rw [List.map_ofFn,List.sum_ofFn]
  apply sum_congr rfl
  intro i _
  simp only [word_eq,fastForm_eq,Function.comp_apply,alphabet,letterAt,one_mul,evaluate]

def fastInclusive (z : Fin 11) (S : Miss) (f : Option (Fin 4)) (c m h : ℕ) (D : Miss) :=
  let B := fastPolynomial 1 D z S f c m + 1
  fastPolynomial B D z S f c m / B^h % B

theorem fastInclusive_eq (z : Fin 11) (S : Miss) (f : Option (Fin 4)) (c m h : ℕ) (D : Miss) :
    fastInclusive z S f c m h D = inclusive (alphabet z) S f c m h D := by
  simp only [fastInclusive,fastPolynomial_eq,inclusive]

theorem fixed_eq (z : Fin 11) (S : Miss) (f : Option (Fin 4)) (c m h : ℕ) (D : Miss)
    (hc : c ≤ 33) (hm : m ≤ 14) :
    fastPolynomial (2^800) D z S f c m / (2^800)^h % (2^800) =
      inclusive (alphabet z) S f c m h D := by
  rw [fastPolynomial_eq,polynomial_eq,inclusive_eq]
  apply extract_large
  rw [← polynomial_eq,polynomial,weight_grouped]
  refine lt_of_le_of_lt (weight_bound _ _ _ (evaluate_le D (alphabet z) S f c m)) ?_
  rw [alphabet_size]
  have hf : must f ≤ 1 := by unfold must; split <;> decide
  have hn := (Paths.limits z.val).2
  have ht : c + (m + must f) ≤ 48 := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul hn (Nat.mul_le_mul
    (show (16 * Paths.radix z.val)^(c + (m + must f)) ≤ (16 * 2048)^48 from
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 hn) _).trans
      (Nat.pow_le_pow_right (by decide) ht))
    (Nat.pow_le_pow_right (by decide : 0 < 4) hm))) (by decide +kernel)
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

def bucket (n : ℕ) (idx : ℕ → ℕ) (j : ℕ) :=
  ∑ i ∈ range n, if idx i = j then 1 else 0

theorem by_bucket (n k : ℕ) (idx G : ℕ → ℕ) (h : ∀ i < n, idx i < k) :
    (∑ j ∈ range k, bucket n idx j * G j) = ∑ i ∈ range n, G (idx i) := by
  simp only [bucket,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp [ite_mul,h i (mem_range.mp hi)]

theorem bucket_eq (n k : ℕ) (idx freq : ℕ → ℕ) (hn : n ≤ 2048)
    (h : ∀ i < n, idx i < k) (hs : ∀ j < k, freq j < 4096)
    (e : (∑ i ∈ range n, 4096^idx i) = series k 4096 freq) (j : ℕ) (hj : j < k) :
    freq j = bucket n idx j := by
  have small (l : ℕ) (_ : l < k) : bucket n idx l < 4096 := by
    have ub : bucket n idx l ≤ ∑ _ ∈ range n, 1 :=
      sum_le_sum fun i _ => by split <;> decide
    simp only [sum_const,card_range,smul_eq_mul,mul_one] at ub
    omega
  have eq : series k 4096 (bucket n idx) = series k 4096 freq :=
    (by_bucket n k idx (fun i => 4096^i) h).trans e
  rw [← extract_series k 4096 freq hs j hj,← eq,extract_series _ _ _ small _ hj]

def walk (R : ℕ) (F : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => F x + walk R F n (x/R)

theorem walk_eq (R : ℕ) (F : ℕ → ℕ) (n x : ℕ) :
    walk R F n x = ∑ i ∈ range n, F (x/R^i) := by
  induction n generalizing x with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk,ih,sum_range_succ',add_comm]
    simp only [Nat.div_div_eq_div_mul,pow_succ',pow_zero,Nat.div_one]

def histogram (R : ℕ) (F : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => F x + 4096 * histogram R F n (x/R)

theorem histogram_eq (R : ℕ) (F : ℕ → ℕ) (n x : ℕ) :
    histogram R F n x = series n 4096 (fun i => F (x/R^i)) := by
  induction n generalizing x with
  | zero => simp [histogram,series]
  | succ n ih =>
    rw [histogram,ih,peel]
    simp only [Nat.div_div_eq_div_mul,pow_succ',pow_zero,Nat.div_one]

def verifyWords (F : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, x, y =>
      ((decide (0 < n) && x%65536 == x/65536%65536 && y%4096 == y/4096%4096) ||
         F (x%65536) (y%4096)) && verifyWords F n (x/65536) (y/4096)

theorem verifyWords_eq (F : ℕ → ℕ → Bool) (n x y : ℕ) :
    verifyWords F n x y = true ↔ ∀ i < n, F (x/65536^i%65536) (y/4096^i%4096) = true := by
  induction n generalizing x y with
  | zero => simp [verifyWords]
  | succ n ih =>
    rw [verifyWords,Bool.and_eq_true,ih,Nat.forall_lt_succ_left]
    simp only [Nat.div_div_eq_div_mul,pow_succ',pow_zero,Nat.div_one,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    constructor
    · rintro ⟨h,g⟩
      refine ⟨?_,g⟩
      rcases h with ⟨⟨hn,hx⟩,hy⟩|h
      · rw [hx,hy]
        simpa using g 0 hn
      · exact h
    · exact fun h => ⟨Or.inr h.1,h.2⟩

def readFactor (x r : ℕ) :=
  let v := x / 2^(12 + 32*r)
  v % 65536 + 2^800 * (v / 65536 % 65536)

def checkEntry (z : Fin 11) (D : Miss) (k table x j : ℕ) :=
  let F := fastForm (2^800) D z (wordDigits x)
  let G := readFactor (table / (2^172)^j)
  decide (j < k) && (F 0 == G 0) && (F 1 == G 1) && (F 2 == G 2) &&
    (F 3 == G 3) && (F 4 == G 4)

def checkProfile (z : Fin 11) (D : Miss) (k table ix : ℕ) :=
  verifyWords (checkEntry z D k table) (Paths.radix z.val) (Paths.lookup z.val) ix &&
    (walk 4096 (fun j => 4096^(j%4096)) (Paths.radix z.val) ix ==
      histogram (2^172) (fun x => x%4096) k table)

def atFactors (S : Miss) (f : Option (Fin 4)) (c m : ℕ) (F : ℕ → ℕ) :=
  F 0 ^ c * ((positions S).map fun a => F (a.val+1)).sum ^ m *
    (f.toList.map fun a => F (a.val+1)).prod

theorem entry_eq (z : Fin 11) (D : Miss) (k table x j : ℕ)
    (he : checkEntry z D k table x j = true) (S : Miss) (f : Option (Fin 4)) (c m : ℕ) :
    j < k ∧ atFactors S f c m (readFactor (table / (2^172)^j)) =
      atFactors S f c m (fastForm (2^800) D z (wordDigits x)) := by
  simp only [checkEntry,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at he
  rcases he with ⟨⟨⟨⟨⟨hj,h0⟩,h1⟩,h2⟩,h3⟩,h4⟩
  have ha : (fun a : Fin 4 => readFactor (table / (2^172)^j) (a.val+1)) =
      (fun a : Fin 4 => fastForm (2^800) D z (wordDigits x) (a.val+1)) := by
    funext a
    fin_cases a
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm
    · exact h4.symm
  refine ⟨hj,?_⟩
  unfold atFactors
  rw [ha,h0]

def profilePolynomial (S : Miss) (f : Option (Fin 4)) (c m k table : ℕ) :=
  walk (2^172) (fun x => x%4096 * atFactors S f c m (readFactor x)) k table

theorem profilePolynomial_eq (z : Fin 11) (D S : Miss) (f : Option (Fin 4))
    (c m k table ix : ℕ) (ok : checkProfile z D k table ix = true) :
    profilePolynomial S f c m k table = fastPolynomial (2^800) D z S f c m := by
  let n := Paths.radix z.val
  let idx := fun i => ix/4096^i%4096
  let freq := fun j => table/(2^172)^j%4096
  let G := fun j => atFactors S f c m (readFactor (table/(2^172)^j))
  let F := fun w => atFactors S f c m (fastForm (2^800) D z (wordDigits w))
  rw [checkProfile,Bool.and_eq_true,verifyWords_eq,beq_iff_eq,walk_eq,histogram_eq] at ok
  have h (i : ℕ) (hi : i < n) :
      idx i < k ∧ G (idx i) = F (_root_.Alias29.Alphabet.word (Paths.lookup z.val) i) := by
    have a := entry_eq _ _ _ _ _ _ (ok.1 i hi) S f c m
    simpa only [_root_.Alias29.Alphabet.word,pow_mul,show (2:ℕ)^16 = 65536 by decide]
      using a
  have bound := fun i hi => (h i hi).1
  have he := bucket_eq n k idx freq (Paths.limits z.val).2 bound
    (fun _ _ => Nat.mod_lt _ (by decide)) ok.2
  rw [profilePolynomial,walk_eq,fastPolynomial,peel_eq]
  change (∑ j ∈ range k, freq j * G j) =
    ∑ i ∈ range n, F (_root_.Alias29.Alphabet.word (Paths.lookup z.val) i)
  refine Eq.trans ?_ ((by_bucket n k idx G bound).trans ?_)
  · exact sum_congr rfl fun j hj => congrArg (· * G j) (he j (mem_range.mp hj))
  · exact sum_congr rfl fun i hi => (h i (mem_range.mp hi)).2

def representative (z : Fin 11) : Fin 11 :=
  if z.val = 0 then 0 else if z.val = 1 then 1 else if z.val < 8 then 2 else 8

theorem check_representative (z : Fin 11) (D : Miss) (k table ix : ℕ) :
    checkProfile z D k table ix = checkProfile (representative z) D k table ix := by
  have h : Paths.radix z.val = Paths.radix (representative z).val ∧
      Paths.lookup z.val = Paths.lookup (representative z).val := by
    fin_cases z <;> constructor <;> rfl
  have eq : checkEntry z D k table = checkEntry (representative z) D k table := by
    funext x j
    unfold checkEntry fastForm exitCount rectangular
    rw [h.1,h.2]
  rw [checkProfile,checkProfile,eq,h.1,h.2]

theorem profile_digit (z : Fin 11) (D S : Miss) (f : Option (Fin 4))
    (c m h k table ix : ℕ) (ok : checkProfile (representative z) D k table ix = true)
    (hc : c ≤ 33) (hm : m ≤ 14) :
    profilePolynomial S f c m k table / (2^800)^h % (2^800) =
      inclusive (alphabet z) S f c m h D := by
  rw [profilePolynomial_eq z D S f c m k table ix ((check_representative _ _ _ _ _).trans ok)]
  exact fixed_eq z S f c m h D hc hm

set_option Elab.async false

-- Begin checked profiles
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile0_0 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 0 0; (p.data,p.indices))
def data0_0 := profile0_0.1
def indices0_0 := profile0_0.2
theorem valid0_0 : checkProfile 0 ∅ 1 data0_0 indices0_0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile0_1 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 0 1; (p.data,p.indices))
def data0_1 := profile0_1.1
def indices0_1 := profile0_1.2
theorem valid0_1 : checkProfile 0 {0} 8 data0_1 indices0_1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile0_2 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 0 2; (p.data,p.indices))
def data0_2 := profile0_2.1
def indices0_2 := profile0_2.2
theorem valid0_2 : checkProfile 0 {1} 8 data0_2 indices0_2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile0_3 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 0 3; (p.data,p.indices))
def data0_3 := profile0_3.1
def indices0_3 := profile0_3.2
theorem valid0_3 : checkProfile 0 {0,1} 36 data0_3 indices0_3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile0_4 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 0 4; (p.data,p.indices))
def data0_4 := profile0_4.1
def indices0_4 := profile0_4.2
theorem valid0_4 : checkProfile 0 {2} 8 data0_4 indices0_4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile0_5 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 0 5; (p.data,p.indices))
def data0_5 := profile0_5.1
def indices0_5 := profile0_5.2
theorem valid0_5 : checkProfile 0 {0,2} 43 data0_5 indices0_5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile0_6 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 0 6; (p.data,p.indices))
def data0_6 := profile0_6.1
def indices0_6 := profile0_6.2
theorem valid0_6 : checkProfile 0 {1,2} 36 data0_6 indices0_6 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile0_7 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 0 7; (p.data,p.indices))
def data0_7 := profile0_7.1
def indices0_7 := profile0_7.2
theorem valid0_7 : checkProfile 0 {0,1,2} 65 data0_7 indices0_7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile0_8 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 0 8; (p.data,p.indices))
def data0_8 := profile0_8.1
def indices0_8 := profile0_8.2
theorem valid0_8 : checkProfile 0 {3} 8 data0_8 indices0_8 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile0_9 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 0 9; (p.data,p.indices))
def data0_9 := profile0_9.1
def indices0_9 := profile0_9.2
theorem valid0_9 : checkProfile 0 {0,3} 43 data0_9 indices0_9 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile0_10 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 0 10; (p.data,p.indices))
def data0_10 := profile0_10.1
def indices0_10 := profile0_10.2
theorem valid0_10 : checkProfile 0 {1,3} 43 data0_10 indices0_10 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile0_11 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 0 11; (p.data,p.indices))
def data0_11 := profile0_11.1
def indices0_11 := profile0_11.2
theorem valid0_11 : checkProfile 0 {0,1,3} 100 data0_11 indices0_11 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile0_12 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 0 12; (p.data,p.indices))
def data0_12 := profile0_12.1
def indices0_12 := profile0_12.2
theorem valid0_12 : checkProfile 0 {2,3} 36 data0_12 indices0_12 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile0_13 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 0 13; (p.data,p.indices))
def data0_13 := profile0_13.1
def indices0_13 := profile0_13.2
theorem valid0_13 : checkProfile 0 {0,2,3} 100 data0_13 indices0_13 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile0_14 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 0 14; (p.data,p.indices))
def data0_14 := profile0_14.1
def indices0_14 := profile0_14.2
theorem valid0_14 : checkProfile 0 {1,2,3} 64 data0_14 indices0_14 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile0_15 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 0 15; (p.data,p.indices))
def data0_15 := profile0_15.1
def indices0_15 := profile0_15.2
theorem valid0_15 : checkProfile 0 {0,1,2,3} 64 data0_15 indices0_15 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile1_0 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 1 0; (p.data,p.indices))
def data1_0 := profile1_0.1
def indices1_0 := profile1_0.2
theorem valid1_0 : checkProfile 1 ∅ 1 data1_0 indices1_0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile1_1 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 1 1; (p.data,p.indices))
def data1_1 := profile1_1.1
def indices1_1 := profile1_1.2
theorem valid1_1 : checkProfile 1 {0} 7 data1_1 indices1_1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile1_2 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 1 2; (p.data,p.indices))
def data1_2 := profile1_2.1
def indices1_2 := profile1_2.2
theorem valid1_2 : checkProfile 1 {1} 7 data1_2 indices1_2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile1_3 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 1 3; (p.data,p.indices))
def data1_3 := profile1_3.1
def indices1_3 := profile1_3.2
theorem valid1_3 : checkProfile 1 {0,1} 37 data1_3 indices1_3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile1_4 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 1 4; (p.data,p.indices))
def data1_4 := profile1_4.1
def indices1_4 := profile1_4.2
theorem valid1_4 : checkProfile 1 {2} 7 data1_4 indices1_4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile1_5 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 1 5; (p.data,p.indices))
def data1_5 := profile1_5.1
def indices1_5 := profile1_5.2
theorem valid1_5 : checkProfile 1 {0,2} 43 data1_5 indices1_5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile1_6 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 1 6; (p.data,p.indices))
def data1_6 := profile1_6.1
def indices1_6 := profile1_6.2
theorem valid1_6 : checkProfile 1 {1,2} 37 data1_6 indices1_6 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile1_7 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 1 7; (p.data,p.indices))
def data1_7 := profile1_7.1
def indices1_7 := profile1_7.2
theorem valid1_7 : checkProfile 1 {0,1,2} 108 data1_7 indices1_7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile1_8 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 1 8; (p.data,p.indices))
def data1_8 := profile1_8.1
def indices1_8 := profile1_8.2
theorem valid1_8 : checkProfile 1 {3} 7 data1_8 indices1_8 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile1_9 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 1 9; (p.data,p.indices))
def data1_9 := profile1_9.1
def indices1_9 := profile1_9.2
theorem valid1_9 : checkProfile 1 {0,3} 43 data1_9 indices1_9 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile1_10 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 1 10; (p.data,p.indices))
def data1_10 := profile1_10.1
def indices1_10 := profile1_10.2
theorem valid1_10 : checkProfile 1 {1,3} 43 data1_10 indices1_10 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile1_11 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 1 11; (p.data,p.indices))
def data1_11 := profile1_11.1
def indices1_11 := profile1_11.2
theorem valid1_11 : checkProfile 1 {0,1,3} 150 data1_11 indices1_11 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile1_12 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 1 12; (p.data,p.indices))
def data1_12 := profile1_12.1
def indices1_12 := profile1_12.2
theorem valid1_12 : checkProfile 1 {2,3} 37 data1_12 indices1_12 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile1_13 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 1 13; (p.data,p.indices))
def data1_13 := profile1_13.1
def indices1_13 := profile1_13.2
theorem valid1_13 : checkProfile 1 {0,2,3} 150 data1_13 indices1_13 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile1_14 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 1 14; (p.data,p.indices))
def data1_14 := profile1_14.1
def indices1_14 := profile1_14.2
theorem valid1_14 : checkProfile 1 {1,2,3} 108 data1_14 indices1_14 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile1_15 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 1 15; (p.data,p.indices))
def data1_15 := profile1_15.1
def indices1_15 := profile1_15.2
theorem valid1_15 : checkProfile 1 {0,1,2,3} 108 data1_15 indices1_15 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile2_0 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 2 0; (p.data,p.indices))
def data2_0 := profile2_0.1
def indices2_0 := profile2_0.2
theorem valid2_0 : checkProfile 2 ∅ 1 data2_0 indices2_0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile2_1 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 2 1; (p.data,p.indices))
def data2_1 := profile2_1.1
def indices2_1 := profile2_1.2
theorem valid2_1 : checkProfile 2 {0} 9 data2_1 indices2_1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile2_2 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 2 2; (p.data,p.indices))
def data2_2 := profile2_2.1
def indices2_2 := profile2_2.2
theorem valid2_2 : checkProfile 2 {1} 9 data2_2 indices2_2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile2_3 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 2 3; (p.data,p.indices))
def data2_3 := profile2_3.1
def indices2_3 := profile2_3.2
theorem valid2_3 : checkProfile 2 {0,1} 63 data2_3 indices2_3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile2_4 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 2 4; (p.data,p.indices))
def data2_4 := profile2_4.1
def indices2_4 := profile2_4.2
theorem valid2_4 : checkProfile 2 {2} 9 data2_4 indices2_4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile2_5 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 2 5; (p.data,p.indices))
def data2_5 := profile2_5.1
def indices2_5 := profile2_5.2
theorem valid2_5 : checkProfile 2 {0,2} 71 data2_5 indices2_5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile2_6 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 2 6; (p.data,p.indices))
def data2_6 := profile2_6.1
def indices2_6 := profile2_6.2
theorem valid2_6 : checkProfile 2 {1,2} 63 data2_6 indices2_6 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile2_7 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 2 7; (p.data,p.indices))
def data2_7 := profile2_7.1
def indices2_7 := profile2_7.2
theorem valid2_7 : checkProfile 2 {0,1,2} 251 data2_7 indices2_7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile2_8 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 2 8; (p.data,p.indices))
def data2_8 := profile2_8.1
def indices2_8 := profile2_8.2
theorem valid2_8 : checkProfile 2 {3} 9 data2_8 indices2_8 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile2_9 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 2 9; (p.data,p.indices))
def data2_9 := profile2_9.1
def indices2_9 := profile2_9.2
theorem valid2_9 : checkProfile 2 {0,3} 71 data2_9 indices2_9 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile2_10 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 2 10; (p.data,p.indices))
def data2_10 := profile2_10.1
def indices2_10 := profile2_10.2
theorem valid2_10 : checkProfile 2 {1,3} 71 data2_10 indices2_10 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile2_11 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 2 11; (p.data,p.indices))
def data2_11 := profile2_11.1
def indices2_11 := profile2_11.2
theorem valid2_11 : checkProfile 2 {0,1,3} 323 data2_11 indices2_11 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile2_12 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 2 12; (p.data,p.indices))
def data2_12 := profile2_12.1
def indices2_12 := profile2_12.2
theorem valid2_12 : checkProfile 2 {2,3} 63 data2_12 indices2_12 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile2_13 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 2 13; (p.data,p.indices))
def data2_13 := profile2_13.1
def indices2_13 := profile2_13.2
theorem valid2_13 : checkProfile 2 {0,2,3} 323 data2_13 indices2_13 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile2_14 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 2 14; (p.data,p.indices))
def data2_14 := profile2_14.1
def indices2_14 := profile2_14.2
theorem valid2_14 : checkProfile 2 {1,2,3} 251 data2_14 indices2_14 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile2_15 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 2 15; (p.data,p.indices))
def data2_15 := profile2_15.1
def indices2_15 := profile2_15.2
theorem valid2_15 : checkProfile 2 {0,1,2,3} 251 data2_15 indices2_15 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile3_0 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 3 0; (p.data,p.indices))
def data3_0 := profile3_0.1
def indices3_0 := profile3_0.2
theorem valid3_0 : checkProfile 8 ∅ 1 data3_0 indices3_0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile3_1 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 3 1; (p.data,p.indices))
def data3_1 := profile3_1.1
def indices3_1 := profile3_1.2
theorem valid3_1 : checkProfile 8 {0} 8 data3_1 indices3_1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile3_2 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 3 2; (p.data,p.indices))
def data3_2 := profile3_2.1
def indices3_2 := profile3_2.2
theorem valid3_2 : checkProfile 8 {1} 8 data3_2 indices3_2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile3_3 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 3 3; (p.data,p.indices))
def data3_3 := profile3_3.1
def indices3_3 := profile3_3.2
theorem valid3_3 : checkProfile 8 {0,1} 54 data3_3 indices3_3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile3_4 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 3 4; (p.data,p.indices))
def data3_4 := profile3_4.1
def indices3_4 := profile3_4.2
theorem valid3_4 : checkProfile 8 {2} 8 data3_4 indices3_4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile3_5 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 3 5; (p.data,p.indices))
def data3_5 := profile3_5.1
def indices3_5 := profile3_5.2
theorem valid3_5 : checkProfile 8 {0,2} 61 data3_5 indices3_5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile3_6 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 3 6; (p.data,p.indices))
def data3_6 := profile3_6.1
def indices3_6 := profile3_6.2
theorem valid3_6 : checkProfile 8 {1,2} 54 data3_6 indices3_6 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile3_7 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 3 7; (p.data,p.indices))
def data3_7 := profile3_7.1
def indices3_7 := profile3_7.2
theorem valid3_7 : checkProfile 8 {0,1,2} 209 data3_7 indices3_7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile3_8 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 3 8; (p.data,p.indices))
def data3_8 := profile3_8.1
def indices3_8 := profile3_8.2
theorem valid3_8 : checkProfile 8 {3} 8 data3_8 indices3_8 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile3_9 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 3 9; (p.data,p.indices))
def data3_9 := profile3_9.1
def indices3_9 := profile3_9.2
theorem valid3_9 : checkProfile 8 {0,3} 61 data3_9 indices3_9 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile3_10 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 3 10; (p.data,p.indices))
def data3_10 := profile3_10.1
def indices3_10 := profile3_10.2
theorem valid3_10 : checkProfile 8 {1,3} 61 data3_10 indices3_10 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile3_11 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 3 11; (p.data,p.indices))
def data3_11 := profile3_11.1
def indices3_11 := profile3_11.2
theorem valid3_11 : checkProfile 8 {0,1,3} 277 data3_11 indices3_11 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile3_12 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 3 12; (p.data,p.indices))
def data3_12 := profile3_12.1
def indices3_12 := profile3_12.2
theorem valid3_12 : checkProfile 8 {2,3} 54 data3_12 indices3_12 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile3_13 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 3 13; (p.data,p.indices))
def data3_13 := profile3_13.1
def indices3_13 := profile3_13.2
theorem valid3_13 : checkProfile 8 {0,2,3} 277 data3_13 indices3_13 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile3_14 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 3 14; (p.data,p.indices))
def data3_14 := profile3_14.1
def indices3_14 := profile3_14.2
theorem valid3_14 : checkProfile 8 {1,2,3} 209 data3_14 indices3_14 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def profile3_15 : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build 3 15; (p.data,p.indices))
def data3_15 := profile3_15.1
def indices3_15 := profile3_15.2
theorem valid3_15 : checkProfile 8 {0,1,2,3} 209 data3_15 indices3_15 = true := by
  decide +kernel

-- End checked profiles

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def sharedValue (up : Bool) (w e y : ℕ) :=
  y % 2^w * 2^e + up.toNat * (y/2^w) * (2^e-1)

def lo (w : ℕ) (x : ℕ × ℕ) := sharedValue false w x.1 x.2
def hi (w : ℕ) (x : ℕ × ℕ) := sharedValue true w x.1 x.2

def inside (m w : ℕ) (x : ℕ × ℕ) (y : ℕ) :=
  decide (lo w x ≤ y) && decide (y ≤ hi w x) && decide (hi w x ≤ 2 * cap m)

def scanAll (F : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => F n && scanAll F n

def getCode (w codes h i : ℕ) :=
  let group := groupAt w codes h
  (group >>> (16*(w+1)),payload w group / 2^((w+1)*i) % 2^(w+1))

def rowValue (P : Miss → ℕ) (den h i : ℕ) :=
  ceiling (Masks.unpack (fun D => P D / (2^800)^h % (2^800)) [0,1,2,3] (decode i)) den

def rowValid (P : Miss → ℕ) (den m w codes H : ℕ) :=
  scanAll (fun h => scanAll (fun i => inside m w (getCode w codes h i) (rowValue P den h i)) 16) H

theorem scanAll_iff (F : ℕ → Bool) (n : ℕ) :
    scanAll F n = true ↔ ∀ i < n, F i = true := by
  induction n with
  | zero => simp [scanAll]
  | succ n ih =>
    rw [scanAll,Bool.and_eq_true,ih,Nat.forall_lt_succ_right]
    tauto

theorem rowValid_bound (z : Fin 11) (S : Miss) (f : Option (Fin 4)) (c h : Fin 34)
    (m w codes H : ℕ) (P : Miss → ℕ)
    (hp : ∀ D t, P D / (2^800)^t % (2^800) =
      inclusive (alphabet z) S f c.val m t D)
    (ok : rowValid P (denominator (Paths.radix z.val) c.val (m+must f) f) m w codes H = true)
    (hh : h.val < H) (i : ℕ) (hi' : i < 16) :
    let x := getCode w codes h.val i
    let y := numerator z S f c h m (decode i)
    lo w x ≤ y ∧ y ≤ hi w x ∧ hi w x ≤ 2 * cap m := by
  have e := (scanAll_iff _ _).mp ((scanAll_iff _ _).mp ok h.val hh) i hi'
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq,rowValue,hp] at e
  exact ⟨e.1.1,e.1.2,e.2⟩

def freeFactor (a x : ℕ) :=
  if a = 0 then 0 else if a = 1 then readFactor x 3 + readFactor x 4
  else readFactor x 1 + readFactor x 2 + readFactor x 3 + readFactor x 4

def requiredFactor (f : Option (Fin 4)) (x : ℕ) :=
  match f with
  | none => 1
  | some d => readFactor x (d.val+1)

def fastSum (a : ℕ) (f : Option (Fin 4)) (c m k table : ℕ) :=
  walk (2^172) (fun x => x%4096 * (readFactor x 0 ^ c *
    freeFactor a x ^ m * requiredFactor f x)) k table

def bookSupport (a : ℕ) : Miss := if a = 0 then ∅ else if a = 1 then {2,3} else univ

theorem fastSum_eq (a : ℕ) (f : Option (Fin 4)) (c m k table : ℕ) :
    fastSum a f c m k table = profilePolynomial (bookSupport a) f c m k table := by
  have req (x : ℕ) : requiredFactor f x =
      (f.toList.map fun d => readFactor x (d.val+1)).prod := by
    cases f <;> simp [requiredFactor]
  have fr (x : ℕ) : freeFactor a x =
      ((positions (bookSupport a)).map fun d => readFactor x (d.val+1)).sum := by
    have p0 : positions ∅ = [] := by decide
    have p1 : positions {2,3} = [2,3] := by decide
    have p2 : positions univ = [0,1,2,3] := by decide
    unfold freeFactor bookSupport
    split_ifs <;> simp [p0,p1,p2,add_assoc]
  simp only [fastSum,profilePolynomial,req,fr,atFactors]

def pick (D : Miss) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ) :=
  (if 3 ∈ D then (if 2 ∈ D then (if 1 ∈ D then (if 0 ∈ D then v15 else v14) else (if 0 ∈ D then v13 else v12)) else (if 1 ∈ D then (if 0 ∈ D then v11 else v10) else (if 0 ∈ D then v9 else v8))) else (if 2 ∈ D then (if 1 ∈ D then (if 0 ∈ D then v7 else v6) else (if 0 ∈ D then v5 else v4)) else (if 1 ∈ D then (if 0 ∈ D then v3 else v2) else (if 0 ∈ D then v1 else v0))))

theorem pick_spec (D : Miss) (Q : Miss → ℕ → Prop)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ)
    (p0 : Q ∅ v0)
    (p1 : Q {0} v1)
    (p2 : Q {1} v2)
    (p3 : Q {0,1} v3)
    (p4 : Q {2} v4)
    (p5 : Q {0,2} v5)
    (p6 : Q {1,2} v6)
    (p7 : Q {0,1,2} v7)
    (p8 : Q {3} v8)
    (p9 : Q {0,3} v9)
    (p10 : Q {1,3} v10)
    (p11 : Q {0,1,3} v11)
    (p12 : Q {2,3} v12)
    (p13 : Q {0,2,3} v13)
    (p14 : Q {1,2,3} v14)
    (p15 : Q {0,1,2,3} v15)
    : Q D (pick D v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15) := by
  unfold pick
  by_cases h3 : 3 ∈ D
    <;> by_cases h2 : 2 ∈ D
    <;> by_cases h1 : 1 ∈ D
    <;> by_cases h0 : 0 ∈ D
  all_goals simp only [h0,h1,h2,h3,if_false,if_true]
  · have e : D = {0,1,2,3} := by ext j; fin_cases j <;> simp [h0,h1,h2,h3]
    rw [e]
    exact p15
  · have e : D = {1,2,3} := by ext j; fin_cases j <;> simp [h0,h1,h2,h3]
    rw [e]
    exact p14
  · have e : D = {0,2,3} := by ext j; fin_cases j <;> simp [h0,h1,h2,h3]
    rw [e]
    exact p13
  · have e : D = {2,3} := by ext j; fin_cases j <;> simp [h0,h1,h2,h3]
    rw [e]
    exact p12
  · have e : D = {0,1,3} := by ext j; fin_cases j <;> simp [h0,h1,h2,h3]
    rw [e]
    exact p11
  · have e : D = {1,3} := by ext j; fin_cases j <;> simp [h0,h1,h2,h3]
    rw [e]
    exact p10
  · have e : D = {0,3} := by ext j; fin_cases j <;> simp [h0,h1,h2,h3]
    rw [e]
    exact p9
  · have e : D = {3} := by ext j; fin_cases j <;> simp [h0,h1,h2,h3]
    rw [e]
    exact p8
  · have e : D = {0,1,2} := by ext j; fin_cases j <;> simp [h0,h1,h2,h3]
    rw [e]
    exact p7
  · have e : D = {1,2} := by ext j; fin_cases j <;> simp [h0,h1,h2,h3]
    rw [e]
    exact p6
  · have e : D = {0,2} := by ext j; fin_cases j <;> simp [h0,h1,h2,h3]
    rw [e]
    exact p5
  · have e : D = {2} := by ext j; fin_cases j <;> simp [h0,h1,h2,h3]
    rw [e]
    exact p4
  · have e : D = {0,1} := by ext j; fin_cases j <;> simp [h0,h1,h2,h3]
    rw [e]
    exact p3
  · have e : D = {1} := by ext j; fin_cases j <;> simp [h0,h1,h2,h3]
    rw [e]
    exact p2
  · have e : D = {0} := by ext j; fin_cases j <;> simp [h0,h1,h2,h3]
    rw [e]
    exact p1
  · have e : D = ∅ := by ext j; fin_cases j <;> simp [h0,h1,h2,h3]
    rw [e]
    exact p0

def poly0 (f : Option (Fin 4)) (c m : ℕ) (D : Miss) :=
  pick D
    (fastSum 0 f c m 1 data0_0)
    (fastSum 0 f c m 8 data0_1)
    (fastSum 0 f c m 8 data0_2)
    (fastSum 0 f c m 36 data0_3)
    (fastSum 0 f c m 8 data0_4)
    (fastSum 0 f c m 43 data0_5)
    (fastSum 0 f c m 36 data0_6)
    (fastSum 0 f c m 65 data0_7)
    (fastSum 0 f c m 8 data0_8)
    (fastSum 0 f c m 43 data0_9)
    (fastSum 0 f c m 43 data0_10)
    (fastSum 0 f c m 100 data0_11)
    (fastSum 0 f c m 36 data0_12)
    (fastSum 0 f c m 100 data0_13)
    (fastSum 0 f c m 64 data0_14)
    (fastSum 0 f c m 64 data0_15)

theorem poly0_eq (z : Fin 11) (hz : representative z = 0) (f : Option (Fin 4))
    (c m h : ℕ) (hc : c ≤ 33) (hm : m ≤ 14) (D : Miss) :
    poly0 f c m D / (2^800)^h % (2^800) =
      inclusive (alphabet z) (bookSupport 0) f c m h D := by
  unfold poly0
  apply pick_spec D (fun d x => x / (2^800)^h % (2^800) =
    inclusive (alphabet z) (bookSupport 0) f c m h d)
  all_goals rw [fastSum_eq]
  · exact profile_digit z _ _ f c m h _ _ indices0_0 (by rw [hz]; exact valid0_0) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices0_1 (by rw [hz]; exact valid0_1) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices0_2 (by rw [hz]; exact valid0_2) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices0_3 (by rw [hz]; exact valid0_3) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices0_4 (by rw [hz]; exact valid0_4) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices0_5 (by rw [hz]; exact valid0_5) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices0_6 (by rw [hz]; exact valid0_6) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices0_7 (by rw [hz]; exact valid0_7) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices0_8 (by rw [hz]; exact valid0_8) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices0_9 (by rw [hz]; exact valid0_9) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices0_10 (by rw [hz]; exact valid0_10) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices0_11 (by rw [hz]; exact valid0_11) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices0_12 (by rw [hz]; exact valid0_12) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices0_13 (by rw [hz]; exact valid0_13) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices0_14 (by rw [hz]; exact valid0_14) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices0_15 (by rw [hz]; exact valid0_15) hc hm

def poly1 (f : Option (Fin 4)) (c m : ℕ) (D : Miss) :=
  pick D
    (fastSum 1 f c m 1 data1_0)
    (fastSum 1 f c m 7 data1_1)
    (fastSum 1 f c m 7 data1_2)
    (fastSum 1 f c m 37 data1_3)
    (fastSum 1 f c m 7 data1_4)
    (fastSum 1 f c m 43 data1_5)
    (fastSum 1 f c m 37 data1_6)
    (fastSum 1 f c m 108 data1_7)
    (fastSum 1 f c m 7 data1_8)
    (fastSum 1 f c m 43 data1_9)
    (fastSum 1 f c m 43 data1_10)
    (fastSum 1 f c m 150 data1_11)
    (fastSum 1 f c m 37 data1_12)
    (fastSum 1 f c m 150 data1_13)
    (fastSum 1 f c m 108 data1_14)
    (fastSum 1 f c m 108 data1_15)

theorem poly1_eq (z : Fin 11) (hz : representative z = 1) (f : Option (Fin 4))
    (c m h : ℕ) (hc : c ≤ 33) (hm : m ≤ 14) (D : Miss) :
    poly1 f c m D / (2^800)^h % (2^800) =
      inclusive (alphabet z) (bookSupport 1) f c m h D := by
  unfold poly1
  apply pick_spec D (fun d x => x / (2^800)^h % (2^800) =
    inclusive (alphabet z) (bookSupport 1) f c m h d)
  all_goals rw [fastSum_eq]
  · exact profile_digit z _ _ f c m h _ _ indices1_0 (by rw [hz]; exact valid1_0) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_1 (by rw [hz]; exact valid1_1) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_2 (by rw [hz]; exact valid1_2) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_3 (by rw [hz]; exact valid1_3) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_4 (by rw [hz]; exact valid1_4) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_5 (by rw [hz]; exact valid1_5) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_6 (by rw [hz]; exact valid1_6) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_7 (by rw [hz]; exact valid1_7) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_8 (by rw [hz]; exact valid1_8) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_9 (by rw [hz]; exact valid1_9) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_10 (by rw [hz]; exact valid1_10) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_11 (by rw [hz]; exact valid1_11) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_12 (by rw [hz]; exact valid1_12) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_13 (by rw [hz]; exact valid1_13) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_14 (by rw [hz]; exact valid1_14) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_15 (by rw [hz]; exact valid1_15) hc hm

def poly2 (f : Option (Fin 4)) (c m : ℕ) (D : Miss) :=
  pick D
    (fastSum 2 f c m 1 data2_0)
    (fastSum 2 f c m 9 data2_1)
    (fastSum 2 f c m 9 data2_2)
    (fastSum 2 f c m 63 data2_3)
    (fastSum 2 f c m 9 data2_4)
    (fastSum 2 f c m 71 data2_5)
    (fastSum 2 f c m 63 data2_6)
    (fastSum 2 f c m 251 data2_7)
    (fastSum 2 f c m 9 data2_8)
    (fastSum 2 f c m 71 data2_9)
    (fastSum 2 f c m 71 data2_10)
    (fastSum 2 f c m 323 data2_11)
    (fastSum 2 f c m 63 data2_12)
    (fastSum 2 f c m 323 data2_13)
    (fastSum 2 f c m 251 data2_14)
    (fastSum 2 f c m 251 data2_15)

theorem poly2_eq (z : Fin 11) (hz : representative z = 2) (f : Option (Fin 4))
    (c m h : ℕ) (hc : c ≤ 33) (hm : m ≤ 14) (D : Miss) :
    poly2 f c m D / (2^800)^h % (2^800) =
      inclusive (alphabet z) (bookSupport 2) f c m h D := by
  unfold poly2
  apply pick_spec D (fun d x => x / (2^800)^h % (2^800) =
    inclusive (alphabet z) (bookSupport 2) f c m h d)
  all_goals rw [fastSum_eq]
  · exact profile_digit z _ _ f c m h _ _ indices2_0 (by rw [hz]; exact valid2_0) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices2_1 (by rw [hz]; exact valid2_1) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices2_2 (by rw [hz]; exact valid2_2) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices2_3 (by rw [hz]; exact valid2_3) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices2_4 (by rw [hz]; exact valid2_4) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices2_5 (by rw [hz]; exact valid2_5) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices2_6 (by rw [hz]; exact valid2_6) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices2_7 (by rw [hz]; exact valid2_7) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices2_8 (by rw [hz]; exact valid2_8) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices2_9 (by rw [hz]; exact valid2_9) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices2_10 (by rw [hz]; exact valid2_10) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices2_11 (by rw [hz]; exact valid2_11) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices2_12 (by rw [hz]; exact valid2_12) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices2_13 (by rw [hz]; exact valid2_13) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices2_14 (by rw [hz]; exact valid2_14) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices2_15 (by rw [hz]; exact valid2_15) hc hm

def poly3 (f : Option (Fin 4)) (c m : ℕ) (D : Miss) :=
  pick D
    (fastSum 3 f c m 1 data3_0)
    (fastSum 3 f c m 8 data3_1)
    (fastSum 3 f c m 8 data3_2)
    (fastSum 3 f c m 54 data3_3)
    (fastSum 3 f c m 8 data3_4)
    (fastSum 3 f c m 61 data3_5)
    (fastSum 3 f c m 54 data3_6)
    (fastSum 3 f c m 209 data3_7)
    (fastSum 3 f c m 8 data3_8)
    (fastSum 3 f c m 61 data3_9)
    (fastSum 3 f c m 61 data3_10)
    (fastSum 3 f c m 277 data3_11)
    (fastSum 3 f c m 54 data3_12)
    (fastSum 3 f c m 277 data3_13)
    (fastSum 3 f c m 209 data3_14)
    (fastSum 3 f c m 209 data3_15)

theorem poly3_eq (z : Fin 11) (hz : representative z = 8) (f : Option (Fin 4))
    (c m h : ℕ) (hc : c ≤ 33) (hm : m ≤ 14) (D : Miss) :
    poly3 f c m D / (2^800)^h % (2^800) =
      inclusive (alphabet z) (bookSupport 3) f c m h D := by
  unfold poly3
  apply pick_spec D (fun d x => x / (2^800)^h % (2^800) =
    inclusive (alphabet z) (bookSupport 3) f c m h d)
  all_goals rw [fastSum_eq]
  · exact profile_digit z _ _ f c m h _ _ indices3_0 (by rw [hz]; exact valid3_0) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices3_1 (by rw [hz]; exact valid3_1) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices3_2 (by rw [hz]; exact valid3_2) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices3_3 (by rw [hz]; exact valid3_3) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices3_4 (by rw [hz]; exact valid3_4) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices3_5 (by rw [hz]; exact valid3_5) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices3_6 (by rw [hz]; exact valid3_6) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices3_7 (by rw [hz]; exact valid3_7) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices3_8 (by rw [hz]; exact valid3_8) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices3_9 (by rw [hz]; exact valid3_9) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices3_10 (by rw [hz]; exact valid3_10) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices3_11 (by rw [hz]; exact valid3_11) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices3_12 (by rw [hz]; exact valid3_12) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices3_13 (by rw [hz]; exact valid3_13) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices3_14 (by rw [hz]; exact valid3_14) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices3_15 (by rw [hz]; exact valid3_15) hc hm
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option Elab.async false

def segment (F : ℕ → Bool) (a n : ℕ) := scanAll (fun i => F (a+i)) n

theorem segment_append {F : ℕ → Bool} {a n m : ℕ}
    (u : segment F a n = true) (v : segment F (a+n) m = true) :
    segment F a (n+m) = true := by
  simp only [segment,scanAll_iff] at *
  intro i hi
  by_cases h : i < n
  · exact u i h
  · rw [show a+i = a+n+(i-n) by omega]
    exact v _ (by omega)

def cell (poly : Option (Fin 4) → ℕ → ℕ → Miss → ℕ) (N H M : ℕ)
    (f : Option (Fin 4)) (data : ℕ → ℕ) (i : ℕ) :=
  let c := i/M
  let m := i%M
  rowValid (poly f c m) (denominator N c (m+must f) f) m (width c m) (data i) H

theorem cell_bound (z : Fin 11) (S : Miss) (f : Option (Fin 4))
    (poly : Option (Fin 4) → ℕ → ℕ → Miss → ℕ) (N H M C : ℕ)
    (data : ℕ → ℕ) (size : Paths.radix z.val = N)
    (eq : ∀ c m h : ℕ, c ≤ 33 → m ≤ 14 → ∀ D,
      poly f c m D / (2^800)^h % (2^800) = inclusive (alphabet z) S f c m h D)
    (valid : segment (cell poly N H M f data) 0 (C*M) = true)
    (c h : Fin 34) (m i : ℕ) (hc : c.val < C) (hh : h.val < H)
    (hm : m < M) (hb : m ≤ 14) (hi' : i < 16) :
    let w := width c.val m
    let x := getCode w (data (c.val*M+m)) h.val i
    let y := numerator z S f c h m (decode i)
    lo w x ≤ y ∧ y ≤ hi w x ∧ hi w x ≤ 2 * cap m := by
  have idx : c.val*M+m < C*M :=
    lt_of_lt_of_le (show c.val*M+m < (c.val+1)*M by rw [add_mul,one_mul]; omega)
      (Nat.mul_le_mul_right M hc)
  have v := (scanAll_iff _ _).mp valid _ idx
  have dm : (c.val*M+m)/M = c.val := by
    rw [add_comm,Nat.add_mul_div_right _ _ (show 0 < M by omega),Nat.div_eq_of_lt hm,zero_add]
  have rm : (c.val*M+m)%M = m := by
    rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hm]
  simp only [zero_add,cell,dm,rm,← size] at v
  exact rowValid_bound z S f c h m _ _ H (poly f c.val m)
    (fun D t => eq c.val m t (by omega) hb D) v hh i hi'

-- Begin interval rows
def r0 := cell poly0 255 19 1 none t0
theorem s0_0 : segment r0 0 4 = true := by decide +kernel
theorem s0_4 : segment r0 4 4 = true := by decide +kernel
theorem s0_8 : segment r0 8 4 = true := by decide +kernel
theorem s0_12 : segment r0 12 2 = true := by decide +kernel
theorem s0_14 : segment r0 14 3 = true := by decide +kernel
theorem s0_17 : segment r0 17 4 = true := by decide +kernel
theorem s0_21 : segment r0 21 4 = true := by decide +kernel
theorem s0_25 : segment r0 25 4 = true := by decide +kernel
theorem s0_29 : segment r0 29 2 = true := by decide +kernel
theorem s0_31 : segment r0 31 3 = true := by decide +kernel
theorem checked0 : segment r0 0 34 = true :=
  (@segment_append r0 0 17 17 (@segment_append r0 0 8 9 (@segment_append r0 0 4 4 s0_0 s0_4) (@segment_append r0 8 4 5 s0_8 (@segment_append r0 12 2 3 s0_12 s0_14))) (@segment_append r0 17 8 9 (@segment_append r0 17 4 4 s0_17 s0_21) (@segment_append r0 25 4 5 s0_25 (@segment_append r0 29 2 3 s0_29 s0_31))))

def r1 := cell poly1 255 13 15 none t1
theorem s1_0 : segment r1 0 4 = true := by decide +kernel
theorem s1_4 : segment r1 4 4 = true := by decide +kernel
theorem s1_8 : segment r1 8 4 = true := by decide +kernel
theorem s1_12 : segment r1 12 2 = true := by decide +kernel
theorem s1_14 : segment r1 14 3 = true := by decide +kernel
theorem s1_17 : segment r1 17 4 = true := by decide +kernel
theorem s1_21 : segment r1 21 2 = true := by decide +kernel
theorem s1_23 : segment r1 23 3 = true := by decide +kernel
theorem s1_26 : segment r1 26 4 = true := by decide +kernel
theorem s1_30 : segment r1 30 2 = true := by decide +kernel
theorem s1_32 : segment r1 32 3 = true := by decide +kernel
theorem s1_35 : segment r1 35 4 = true := by decide +kernel
theorem s1_39 : segment r1 39 2 = true := by decide +kernel
theorem s1_41 : segment r1 41 3 = true := by decide +kernel
theorem s1_44 : segment r1 44 4 = true := by decide +kernel
theorem s1_48 : segment r1 48 2 = true := by decide +kernel
theorem s1_50 : segment r1 50 3 = true := by decide +kernel
theorem s1_53 : segment r1 53 4 = true := by decide +kernel
theorem s1_57 : segment r1 57 2 = true := by decide +kernel
theorem s1_59 : segment r1 59 3 = true := by decide +kernel
theorem s1_62 : segment r1 62 4 = true := by decide +kernel
theorem s1_66 : segment r1 66 2 = true := by decide +kernel
theorem s1_68 : segment r1 68 3 = true := by decide +kernel
theorem s1_71 : segment r1 71 4 = true := by decide +kernel
theorem s1_75 : segment r1 75 4 = true := by decide +kernel
theorem s1_79 : segment r1 79 4 = true := by decide +kernel
theorem s1_83 : segment r1 83 2 = true := by decide +kernel
theorem s1_85 : segment r1 85 3 = true := by decide +kernel
theorem s1_88 : segment r1 88 4 = true := by decide +kernel
theorem s1_92 : segment r1 92 2 = true := by decide +kernel
theorem s1_94 : segment r1 94 3 = true := by decide +kernel
theorem s1_97 : segment r1 97 4 = true := by decide +kernel
theorem s1_101 : segment r1 101 2 = true := by decide +kernel
theorem s1_103 : segment r1 103 3 = true := by decide +kernel
theorem s1_106 : segment r1 106 4 = true := by decide +kernel
theorem s1_110 : segment r1 110 2 = true := by decide +kernel
theorem s1_112 : segment r1 112 3 = true := by decide +kernel
theorem s1_115 : segment r1 115 4 = true := by decide +kernel
theorem s1_119 : segment r1 119 2 = true := by decide +kernel
theorem s1_121 : segment r1 121 3 = true := by decide +kernel
theorem s1_124 : segment r1 124 4 = true := by decide +kernel
theorem s1_128 : segment r1 128 2 = true := by decide +kernel
theorem s1_130 : segment r1 130 3 = true := by decide +kernel
theorem s1_133 : segment r1 133 4 = true := by decide +kernel
theorem s1_137 : segment r1 137 2 = true := by decide +kernel
theorem s1_139 : segment r1 139 3 = true := by decide +kernel
theorem s1_142 : segment r1 142 4 = true := by decide +kernel
theorem s1_146 : segment r1 146 4 = true := by decide +kernel
theorem s1_150 : segment r1 150 4 = true := by decide +kernel
theorem s1_154 : segment r1 154 2 = true := by decide +kernel
theorem s1_156 : segment r1 156 3 = true := by decide +kernel
theorem s1_159 : segment r1 159 4 = true := by decide +kernel
theorem s1_163 : segment r1 163 2 = true := by decide +kernel
theorem s1_165 : segment r1 165 3 = true := by decide +kernel
theorem s1_168 : segment r1 168 4 = true := by decide +kernel
theorem s1_172 : segment r1 172 2 = true := by decide +kernel
theorem s1_174 : segment r1 174 3 = true := by decide +kernel
theorem s1_177 : segment r1 177 4 = true := by decide +kernel
theorem s1_181 : segment r1 181 2 = true := by decide +kernel
theorem s1_183 : segment r1 183 3 = true := by decide +kernel
theorem s1_186 : segment r1 186 4 = true := by decide +kernel
theorem s1_190 : segment r1 190 2 = true := by decide +kernel
theorem s1_192 : segment r1 192 3 = true := by decide +kernel
theorem s1_195 : segment r1 195 4 = true := by decide +kernel
theorem s1_199 : segment r1 199 2 = true := by decide +kernel
theorem s1_201 : segment r1 201 3 = true := by decide +kernel
theorem s1_204 : segment r1 204 4 = true := by decide +kernel
theorem s1_208 : segment r1 208 2 = true := by decide +kernel
theorem s1_210 : segment r1 210 3 = true := by decide +kernel
theorem s1_213 : segment r1 213 4 = true := by decide +kernel
theorem s1_217 : segment r1 217 2 = true := by decide +kernel
theorem s1_219 : segment r1 219 3 = true := by decide +kernel
theorem s1_222 : segment r1 222 4 = true := by decide +kernel
theorem s1_226 : segment r1 226 2 = true := by decide +kernel
theorem s1_228 : segment r1 228 3 = true := by decide +kernel
theorem s1_231 : segment r1 231 4 = true := by decide +kernel
theorem s1_235 : segment r1 235 2 = true := by decide +kernel
theorem s1_237 : segment r1 237 3 = true := by decide +kernel
theorem s1_240 : segment r1 240 4 = true := by decide +kernel
theorem s1_244 : segment r1 244 2 = true := by decide +kernel
theorem s1_246 : segment r1 246 3 = true := by decide +kernel
theorem s1_249 : segment r1 249 4 = true := by decide +kernel
theorem s1_253 : segment r1 253 2 = true := by decide +kernel
theorem s1_255 : segment r1 255 3 = true := by decide +kernel
theorem s1_258 : segment r1 258 4 = true := by decide +kernel
theorem s1_262 : segment r1 262 2 = true := by decide +kernel
theorem s1_264 : segment r1 264 3 = true := by decide +kernel
theorem s1_267 : segment r1 267 4 = true := by decide +kernel
theorem s1_271 : segment r1 271 2 = true := by decide +kernel
theorem s1_273 : segment r1 273 3 = true := by decide +kernel
theorem s1_276 : segment r1 276 4 = true := by decide +kernel
theorem s1_280 : segment r1 280 2 = true := by decide +kernel
theorem s1_282 : segment r1 282 3 = true := by decide +kernel
theorem checked1 : segment r1 0 285 = true :=
  (@segment_append r1 0 142 143 (@segment_append r1 0 71 71 (@segment_append r1 0 35 36 (@segment_append r1 0 17 18 (@segment_append r1 0 8 9 (@segment_append r1 0 4 4 s1_0 s1_4) (@segment_append r1 8 4 5 s1_8 (@segment_append r1 12 2 3 s1_12 s1_14))) (@segment_append r1 17 9 9 (@segment_append r1 17 4 5 s1_17 (@segment_append r1 21 2 3 s1_21 s1_23)) (@segment_append r1 26 4 5 s1_26 (@segment_append r1 30 2 3 s1_30 s1_32)))) (@segment_append r1 35 18 18 (@segment_append r1 35 9 9 (@segment_append r1 35 4 5 s1_35 (@segment_append r1 39 2 3 s1_39 s1_41)) (@segment_append r1 44 4 5 s1_44 (@segment_append r1 48 2 3 s1_48 s1_50))) (@segment_append r1 53 9 9 (@segment_append r1 53 4 5 s1_53 (@segment_append r1 57 2 3 s1_57 s1_59)) (@segment_append r1 62 4 5 s1_62 (@segment_append r1 66 2 3 s1_66 s1_68))))) (@segment_append r1 71 35 36 (@segment_append r1 71 17 18 (@segment_append r1 71 8 9 (@segment_append r1 71 4 4 s1_71 s1_75) (@segment_append r1 79 4 5 s1_79 (@segment_append r1 83 2 3 s1_83 s1_85))) (@segment_append r1 88 9 9 (@segment_append r1 88 4 5 s1_88 (@segment_append r1 92 2 3 s1_92 s1_94)) (@segment_append r1 97 4 5 s1_97 (@segment_append r1 101 2 3 s1_101 s1_103)))) (@segment_append r1 106 18 18 (@segment_append r1 106 9 9 (@segment_append r1 106 4 5 s1_106 (@segment_append r1 110 2 3 s1_110 s1_112)) (@segment_append r1 115 4 5 s1_115 (@segment_append r1 119 2 3 s1_119 s1_121))) (@segment_append r1 124 9 9 (@segment_append r1 124 4 5 s1_124 (@segment_append r1 128 2 3 s1_128 s1_130)) (@segment_append r1 133 4 5 s1_133 (@segment_append r1 137 2 3 s1_137 s1_139)))))) (@segment_append r1 142 71 72 (@segment_append r1 142 35 36 (@segment_append r1 142 17 18 (@segment_append r1 142 8 9 (@segment_append r1 142 4 4 s1_142 s1_146) (@segment_append r1 150 4 5 s1_150 (@segment_append r1 154 2 3 s1_154 s1_156))) (@segment_append r1 159 9 9 (@segment_append r1 159 4 5 s1_159 (@segment_append r1 163 2 3 s1_163 s1_165)) (@segment_append r1 168 4 5 s1_168 (@segment_append r1 172 2 3 s1_172 s1_174)))) (@segment_append r1 177 18 18 (@segment_append r1 177 9 9 (@segment_append r1 177 4 5 s1_177 (@segment_append r1 181 2 3 s1_181 s1_183)) (@segment_append r1 186 4 5 s1_186 (@segment_append r1 190 2 3 s1_190 s1_192))) (@segment_append r1 195 9 9 (@segment_append r1 195 4 5 s1_195 (@segment_append r1 199 2 3 s1_199 s1_201)) (@segment_append r1 204 4 5 s1_204 (@segment_append r1 208 2 3 s1_208 s1_210))))) (@segment_append r1 213 36 36 (@segment_append r1 213 18 18 (@segment_append r1 213 9 9 (@segment_append r1 213 4 5 s1_213 (@segment_append r1 217 2 3 s1_217 s1_219)) (@segment_append r1 222 4 5 s1_222 (@segment_append r1 226 2 3 s1_226 s1_228))) (@segment_append r1 231 9 9 (@segment_append r1 231 4 5 s1_231 (@segment_append r1 235 2 3 s1_235 s1_237)) (@segment_append r1 240 4 5 s1_240 (@segment_append r1 244 2 3 s1_244 s1_246)))) (@segment_append r1 249 18 18 (@segment_append r1 249 9 9 (@segment_append r1 249 4 5 s1_249 (@segment_append r1 253 2 3 s1_253 s1_255)) (@segment_append r1 258 4 5 s1_258 (@segment_append r1 262 2 3 s1_262 s1_264))) (@segment_append r1 267 9 9 (@segment_append r1 267 4 5 s1_267 (@segment_append r1 271 2 3 s1_271 s1_273)) (@segment_append r1 276 4 5 s1_276 (@segment_append r1 280 2 3 s1_280 s1_282)))))))

def r2 := cell poly1 255 13 14 (some 2) t2
theorem s2_0 : segment r2 0 4 = true := by decide +kernel
theorem s2_4 : segment r2 4 4 = true := by decide +kernel
theorem s2_8 : segment r2 8 4 = true := by decide +kernel
theorem s2_12 : segment r2 12 4 = true := by decide +kernel
theorem s2_16 : segment r2 16 4 = true := by decide +kernel
theorem s2_20 : segment r2 20 4 = true := by decide +kernel
theorem s2_24 : segment r2 24 4 = true := by decide +kernel
theorem s2_28 : segment r2 28 2 = true := by decide +kernel
theorem s2_30 : segment r2 30 3 = true := by decide +kernel
theorem s2_33 : segment r2 33 4 = true := by decide +kernel
theorem s2_37 : segment r2 37 4 = true := by decide +kernel
theorem s2_41 : segment r2 41 4 = true := by decide +kernel
theorem s2_45 : segment r2 45 4 = true := by decide +kernel
theorem s2_49 : segment r2 49 4 = true := by decide +kernel
theorem s2_53 : segment r2 53 4 = true := by decide +kernel
theorem s2_57 : segment r2 57 4 = true := by decide +kernel
theorem s2_61 : segment r2 61 2 = true := by decide +kernel
theorem s2_63 : segment r2 63 3 = true := by decide +kernel
theorem s2_66 : segment r2 66 4 = true := by decide +kernel
theorem s2_70 : segment r2 70 4 = true := by decide +kernel
theorem s2_74 : segment r2 74 4 = true := by decide +kernel
theorem s2_78 : segment r2 78 4 = true := by decide +kernel
theorem s2_82 : segment r2 82 4 = true := by decide +kernel
theorem s2_86 : segment r2 86 4 = true := by decide +kernel
theorem s2_90 : segment r2 90 4 = true := by decide +kernel
theorem s2_94 : segment r2 94 2 = true := by decide +kernel
theorem s2_96 : segment r2 96 3 = true := by decide +kernel
theorem s2_99 : segment r2 99 4 = true := by decide +kernel
theorem s2_103 : segment r2 103 4 = true := by decide +kernel
theorem s2_107 : segment r2 107 4 = true := by decide +kernel
theorem s2_111 : segment r2 111 2 = true := by decide +kernel
theorem s2_113 : segment r2 113 3 = true := by decide +kernel
theorem s2_116 : segment r2 116 4 = true := by decide +kernel
theorem s2_120 : segment r2 120 4 = true := by decide +kernel
theorem s2_124 : segment r2 124 4 = true := by decide +kernel
theorem s2_128 : segment r2 128 2 = true := by decide +kernel
theorem s2_130 : segment r2 130 3 = true := by decide +kernel
theorem s2_133 : segment r2 133 4 = true := by decide +kernel
theorem s2_137 : segment r2 137 4 = true := by decide +kernel
theorem s2_141 : segment r2 141 4 = true := by decide +kernel
theorem s2_145 : segment r2 145 4 = true := by decide +kernel
theorem s2_149 : segment r2 149 4 = true := by decide +kernel
theorem s2_153 : segment r2 153 4 = true := by decide +kernel
theorem s2_157 : segment r2 157 4 = true := by decide +kernel
theorem s2_161 : segment r2 161 2 = true := by decide +kernel
theorem s2_163 : segment r2 163 3 = true := by decide +kernel
theorem s2_166 : segment r2 166 4 = true := by decide +kernel
theorem s2_170 : segment r2 170 4 = true := by decide +kernel
theorem s2_174 : segment r2 174 4 = true := by decide +kernel
theorem s2_178 : segment r2 178 4 = true := by decide +kernel
theorem s2_182 : segment r2 182 4 = true := by decide +kernel
theorem s2_186 : segment r2 186 4 = true := by decide +kernel
theorem s2_190 : segment r2 190 4 = true := by decide +kernel
theorem s2_194 : segment r2 194 2 = true := by decide +kernel
theorem s2_196 : segment r2 196 3 = true := by decide +kernel
theorem s2_199 : segment r2 199 4 = true := by decide +kernel
theorem s2_203 : segment r2 203 4 = true := by decide +kernel
theorem s2_207 : segment r2 207 4 = true := by decide +kernel
theorem s2_211 : segment r2 211 4 = true := by decide +kernel
theorem s2_215 : segment r2 215 4 = true := by decide +kernel
theorem s2_219 : segment r2 219 4 = true := by decide +kernel
theorem s2_223 : segment r2 223 4 = true := by decide +kernel
theorem s2_227 : segment r2 227 2 = true := by decide +kernel
theorem s2_229 : segment r2 229 3 = true := by decide +kernel
theorem s2_232 : segment r2 232 4 = true := by decide +kernel
theorem s2_236 : segment r2 236 4 = true := by decide +kernel
theorem s2_240 : segment r2 240 4 = true := by decide +kernel
theorem s2_244 : segment r2 244 2 = true := by decide +kernel
theorem s2_246 : segment r2 246 3 = true := by decide +kernel
theorem s2_249 : segment r2 249 4 = true := by decide +kernel
theorem s2_253 : segment r2 253 4 = true := by decide +kernel
theorem s2_257 : segment r2 257 4 = true := by decide +kernel
theorem s2_261 : segment r2 261 2 = true := by decide +kernel
theorem s2_263 : segment r2 263 3 = true := by decide +kernel
theorem checked2 : segment r2 0 266 = true :=
  (@segment_append r2 0 133 133 (@segment_append r2 0 66 67 (@segment_append r2 0 33 33 (@segment_append r2 0 16 17 (@segment_append r2 0 8 8 (@segment_append r2 0 4 4 s2_0 s2_4) (@segment_append r2 8 4 4 s2_8 s2_12)) (@segment_append r2 16 8 9 (@segment_append r2 16 4 4 s2_16 s2_20) (@segment_append r2 24 4 5 s2_24 (@segment_append r2 28 2 3 s2_28 s2_30)))) (@segment_append r2 33 16 17 (@segment_append r2 33 8 8 (@segment_append r2 33 4 4 s2_33 s2_37) (@segment_append r2 41 4 4 s2_41 s2_45)) (@segment_append r2 49 8 9 (@segment_append r2 49 4 4 s2_49 s2_53) (@segment_append r2 57 4 5 s2_57 (@segment_append r2 61 2 3 s2_61 s2_63))))) (@segment_append r2 66 33 34 (@segment_append r2 66 16 17 (@segment_append r2 66 8 8 (@segment_append r2 66 4 4 s2_66 s2_70) (@segment_append r2 74 4 4 s2_74 s2_78)) (@segment_append r2 82 8 9 (@segment_append r2 82 4 4 s2_82 s2_86) (@segment_append r2 90 4 5 s2_90 (@segment_append r2 94 2 3 s2_94 s2_96)))) (@segment_append r2 99 17 17 (@segment_append r2 99 8 9 (@segment_append r2 99 4 4 s2_99 s2_103) (@segment_append r2 107 4 5 s2_107 (@segment_append r2 111 2 3 s2_111 s2_113))) (@segment_append r2 116 8 9 (@segment_append r2 116 4 4 s2_116 s2_120) (@segment_append r2 124 4 5 s2_124 (@segment_append r2 128 2 3 s2_128 s2_130)))))) (@segment_append r2 133 66 67 (@segment_append r2 133 33 33 (@segment_append r2 133 16 17 (@segment_append r2 133 8 8 (@segment_append r2 133 4 4 s2_133 s2_137) (@segment_append r2 141 4 4 s2_141 s2_145)) (@segment_append r2 149 8 9 (@segment_append r2 149 4 4 s2_149 s2_153) (@segment_append r2 157 4 5 s2_157 (@segment_append r2 161 2 3 s2_161 s2_163)))) (@segment_append r2 166 16 17 (@segment_append r2 166 8 8 (@segment_append r2 166 4 4 s2_166 s2_170) (@segment_append r2 174 4 4 s2_174 s2_178)) (@segment_append r2 182 8 9 (@segment_append r2 182 4 4 s2_182 s2_186) (@segment_append r2 190 4 5 s2_190 (@segment_append r2 194 2 3 s2_194 s2_196))))) (@segment_append r2 199 33 34 (@segment_append r2 199 16 17 (@segment_append r2 199 8 8 (@segment_append r2 199 4 4 s2_199 s2_203) (@segment_append r2 207 4 4 s2_207 s2_211)) (@segment_append r2 215 8 9 (@segment_append r2 215 4 4 s2_215 s2_219) (@segment_append r2 223 4 5 s2_223 (@segment_append r2 227 2 3 s2_227 s2_229)))) (@segment_append r2 232 17 17 (@segment_append r2 232 8 9 (@segment_append r2 232 4 4 s2_232 s2_236) (@segment_append r2 240 4 5 s2_240 (@segment_append r2 244 2 3 s2_244 s2_246))) (@segment_append r2 249 8 9 (@segment_append r2 249 4 4 s2_249 s2_253) (@segment_append r2 257 4 5 s2_257 (@segment_append r2 261 2 3 s2_261 s2_263)))))))

def r3 := cell poly1 255 13 14 (some 3) t3
theorem s3_0 : segment r3 0 4 = true := by decide +kernel
theorem s3_4 : segment r3 4 4 = true := by decide +kernel
theorem s3_8 : segment r3 8 4 = true := by decide +kernel
theorem s3_12 : segment r3 12 4 = true := by decide +kernel
theorem s3_16 : segment r3 16 4 = true := by decide +kernel
theorem s3_20 : segment r3 20 4 = true := by decide +kernel
theorem s3_24 : segment r3 24 4 = true := by decide +kernel
theorem s3_28 : segment r3 28 2 = true := by decide +kernel
theorem s3_30 : segment r3 30 3 = true := by decide +kernel
theorem s3_33 : segment r3 33 4 = true := by decide +kernel
theorem s3_37 : segment r3 37 4 = true := by decide +kernel
theorem s3_41 : segment r3 41 4 = true := by decide +kernel
theorem s3_45 : segment r3 45 4 = true := by decide +kernel
theorem s3_49 : segment r3 49 4 = true := by decide +kernel
theorem s3_53 : segment r3 53 4 = true := by decide +kernel
theorem s3_57 : segment r3 57 4 = true := by decide +kernel
theorem s3_61 : segment r3 61 2 = true := by decide +kernel
theorem s3_63 : segment r3 63 3 = true := by decide +kernel
theorem s3_66 : segment r3 66 4 = true := by decide +kernel
theorem s3_70 : segment r3 70 4 = true := by decide +kernel
theorem s3_74 : segment r3 74 4 = true := by decide +kernel
theorem s3_78 : segment r3 78 4 = true := by decide +kernel
theorem s3_82 : segment r3 82 4 = true := by decide +kernel
theorem s3_86 : segment r3 86 4 = true := by decide +kernel
theorem s3_90 : segment r3 90 4 = true := by decide +kernel
theorem s3_94 : segment r3 94 2 = true := by decide +kernel
theorem s3_96 : segment r3 96 3 = true := by decide +kernel
theorem s3_99 : segment r3 99 4 = true := by decide +kernel
theorem s3_103 : segment r3 103 4 = true := by decide +kernel
theorem s3_107 : segment r3 107 4 = true := by decide +kernel
theorem s3_111 : segment r3 111 2 = true := by decide +kernel
theorem s3_113 : segment r3 113 3 = true := by decide +kernel
theorem s3_116 : segment r3 116 4 = true := by decide +kernel
theorem s3_120 : segment r3 120 4 = true := by decide +kernel
theorem s3_124 : segment r3 124 4 = true := by decide +kernel
theorem s3_128 : segment r3 128 2 = true := by decide +kernel
theorem s3_130 : segment r3 130 3 = true := by decide +kernel
theorem s3_133 : segment r3 133 4 = true := by decide +kernel
theorem s3_137 : segment r3 137 4 = true := by decide +kernel
theorem s3_141 : segment r3 141 4 = true := by decide +kernel
theorem s3_145 : segment r3 145 4 = true := by decide +kernel
theorem s3_149 : segment r3 149 4 = true := by decide +kernel
theorem s3_153 : segment r3 153 4 = true := by decide +kernel
theorem s3_157 : segment r3 157 4 = true := by decide +kernel
theorem s3_161 : segment r3 161 2 = true := by decide +kernel
theorem s3_163 : segment r3 163 3 = true := by decide +kernel
theorem s3_166 : segment r3 166 4 = true := by decide +kernel
theorem s3_170 : segment r3 170 4 = true := by decide +kernel
theorem s3_174 : segment r3 174 4 = true := by decide +kernel
theorem s3_178 : segment r3 178 4 = true := by decide +kernel
theorem s3_182 : segment r3 182 4 = true := by decide +kernel
theorem s3_186 : segment r3 186 4 = true := by decide +kernel
theorem s3_190 : segment r3 190 4 = true := by decide +kernel
theorem s3_194 : segment r3 194 2 = true := by decide +kernel
theorem s3_196 : segment r3 196 3 = true := by decide +kernel
theorem s3_199 : segment r3 199 4 = true := by decide +kernel
theorem s3_203 : segment r3 203 4 = true := by decide +kernel
theorem s3_207 : segment r3 207 4 = true := by decide +kernel
theorem s3_211 : segment r3 211 4 = true := by decide +kernel
theorem s3_215 : segment r3 215 4 = true := by decide +kernel
theorem s3_219 : segment r3 219 4 = true := by decide +kernel
theorem s3_223 : segment r3 223 4 = true := by decide +kernel
theorem s3_227 : segment r3 227 2 = true := by decide +kernel
theorem s3_229 : segment r3 229 3 = true := by decide +kernel
theorem s3_232 : segment r3 232 4 = true := by decide +kernel
theorem s3_236 : segment r3 236 4 = true := by decide +kernel
theorem s3_240 : segment r3 240 4 = true := by decide +kernel
theorem s3_244 : segment r3 244 2 = true := by decide +kernel
theorem s3_246 : segment r3 246 3 = true := by decide +kernel
theorem s3_249 : segment r3 249 4 = true := by decide +kernel
theorem s3_253 : segment r3 253 4 = true := by decide +kernel
theorem s3_257 : segment r3 257 4 = true := by decide +kernel
theorem s3_261 : segment r3 261 2 = true := by decide +kernel
theorem s3_263 : segment r3 263 3 = true := by decide +kernel
theorem checked3 : segment r3 0 266 = true :=
  (@segment_append r3 0 133 133 (@segment_append r3 0 66 67 (@segment_append r3 0 33 33 (@segment_append r3 0 16 17 (@segment_append r3 0 8 8 (@segment_append r3 0 4 4 s3_0 s3_4) (@segment_append r3 8 4 4 s3_8 s3_12)) (@segment_append r3 16 8 9 (@segment_append r3 16 4 4 s3_16 s3_20) (@segment_append r3 24 4 5 s3_24 (@segment_append r3 28 2 3 s3_28 s3_30)))) (@segment_append r3 33 16 17 (@segment_append r3 33 8 8 (@segment_append r3 33 4 4 s3_33 s3_37) (@segment_append r3 41 4 4 s3_41 s3_45)) (@segment_append r3 49 8 9 (@segment_append r3 49 4 4 s3_49 s3_53) (@segment_append r3 57 4 5 s3_57 (@segment_append r3 61 2 3 s3_61 s3_63))))) (@segment_append r3 66 33 34 (@segment_append r3 66 16 17 (@segment_append r3 66 8 8 (@segment_append r3 66 4 4 s3_66 s3_70) (@segment_append r3 74 4 4 s3_74 s3_78)) (@segment_append r3 82 8 9 (@segment_append r3 82 4 4 s3_82 s3_86) (@segment_append r3 90 4 5 s3_90 (@segment_append r3 94 2 3 s3_94 s3_96)))) (@segment_append r3 99 17 17 (@segment_append r3 99 8 9 (@segment_append r3 99 4 4 s3_99 s3_103) (@segment_append r3 107 4 5 s3_107 (@segment_append r3 111 2 3 s3_111 s3_113))) (@segment_append r3 116 8 9 (@segment_append r3 116 4 4 s3_116 s3_120) (@segment_append r3 124 4 5 s3_124 (@segment_append r3 128 2 3 s3_128 s3_130)))))) (@segment_append r3 133 66 67 (@segment_append r3 133 33 33 (@segment_append r3 133 16 17 (@segment_append r3 133 8 8 (@segment_append r3 133 4 4 s3_133 s3_137) (@segment_append r3 141 4 4 s3_141 s3_145)) (@segment_append r3 149 8 9 (@segment_append r3 149 4 4 s3_149 s3_153) (@segment_append r3 157 4 5 s3_157 (@segment_append r3 161 2 3 s3_161 s3_163)))) (@segment_append r3 166 16 17 (@segment_append r3 166 8 8 (@segment_append r3 166 4 4 s3_166 s3_170) (@segment_append r3 174 4 4 s3_174 s3_178)) (@segment_append r3 182 8 9 (@segment_append r3 182 4 4 s3_182 s3_186) (@segment_append r3 190 4 5 s3_190 (@segment_append r3 194 2 3 s3_194 s3_196))))) (@segment_append r3 199 33 34 (@segment_append r3 199 16 17 (@segment_append r3 199 8 8 (@segment_append r3 199 4 4 s3_199 s3_203) (@segment_append r3 207 4 4 s3_207 s3_211)) (@segment_append r3 215 8 9 (@segment_append r3 215 4 4 s3_215 s3_219) (@segment_append r3 223 4 5 s3_223 (@segment_append r3 227 2 3 s3_227 s3_229)))) (@segment_append r3 232 17 17 (@segment_append r3 232 8 9 (@segment_append r3 232 4 4 s3_232 s3_236) (@segment_append r3 240 4 5 s3_240 (@segment_append r3 244 2 3 s3_244 s3_246))) (@segment_append r3 249 8 9 (@segment_append r3 249 4 4 s3_249 s3_253) (@segment_append r3 257 4 5 s3_257 (@segment_append r3 261 2 3 s3_261 s3_263)))))))

def r4 := cell poly2 1445 13 15 none t4
theorem s4_0 : segment r4 0 3 = true := by decide +kernel
theorem s4_3 : segment r4 3 3 = true := by decide +kernel
theorem s4_6 : segment r4 6 3 = true := by decide +kernel
theorem s4_9 : segment r4 9 3 = true := by decide +kernel
theorem s4_12 : segment r4 12 3 = true := by decide +kernel
theorem s4_15 : segment r4 15 3 = true := by decide +kernel
theorem s4_18 : segment r4 18 3 = true := by decide +kernel
theorem s4_21 : segment r4 21 3 = true := by decide +kernel
theorem s4_24 : segment r4 24 3 = true := by decide +kernel
theorem s4_27 : segment r4 27 3 = true := by decide +kernel
theorem s4_30 : segment r4 30 3 = true := by decide +kernel
theorem s4_33 : segment r4 33 3 = true := by decide +kernel
theorem s4_36 : segment r4 36 3 = true := by decide +kernel
theorem s4_39 : segment r4 39 3 = true := by decide +kernel
theorem s4_42 : segment r4 42 3 = true := by decide +kernel
theorem s4_45 : segment r4 45 3 = true := by decide +kernel
theorem s4_48 : segment r4 48 3 = true := by decide +kernel
theorem s4_51 : segment r4 51 3 = true := by decide +kernel
theorem s4_54 : segment r4 54 3 = true := by decide +kernel
theorem s4_57 : segment r4 57 3 = true := by decide +kernel
theorem s4_60 : segment r4 60 3 = true := by decide +kernel
theorem s4_63 : segment r4 63 3 = true := by decide +kernel
theorem s4_66 : segment r4 66 3 = true := by decide +kernel
theorem s4_69 : segment r4 69 3 = true := by decide +kernel
theorem s4_72 : segment r4 72 3 = true := by decide +kernel
theorem s4_75 : segment r4 75 3 = true := by decide +kernel
theorem s4_78 : segment r4 78 3 = true := by decide +kernel
theorem s4_81 : segment r4 81 3 = true := by decide +kernel
theorem s4_84 : segment r4 84 3 = true := by decide +kernel
theorem s4_87 : segment r4 87 3 = true := by decide +kernel
theorem s4_90 : segment r4 90 3 = true := by decide +kernel
theorem s4_93 : segment r4 93 4 = true := by decide +kernel
theorem s4_97 : segment r4 97 3 = true := by decide +kernel
theorem s4_100 : segment r4 100 3 = true := by decide +kernel
theorem s4_103 : segment r4 103 3 = true := by decide +kernel
theorem s4_106 : segment r4 106 3 = true := by decide +kernel
theorem s4_109 : segment r4 109 3 = true := by decide +kernel
theorem s4_112 : segment r4 112 3 = true := by decide +kernel
theorem s4_115 : segment r4 115 3 = true := by decide +kernel
theorem s4_118 : segment r4 118 3 = true := by decide +kernel
theorem s4_121 : segment r4 121 3 = true := by decide +kernel
theorem s4_124 : segment r4 124 3 = true := by decide +kernel
theorem s4_127 : segment r4 127 3 = true := by decide +kernel
theorem s4_130 : segment r4 130 3 = true := by decide +kernel
theorem s4_133 : segment r4 133 3 = true := by decide +kernel
theorem s4_136 : segment r4 136 3 = true := by decide +kernel
theorem s4_139 : segment r4 139 3 = true := by decide +kernel
theorem s4_142 : segment r4 142 4 = true := by decide +kernel
theorem s4_146 : segment r4 146 3 = true := by decide +kernel
theorem s4_149 : segment r4 149 3 = true := by decide +kernel
theorem s4_152 : segment r4 152 3 = true := by decide +kernel
theorem s4_155 : segment r4 155 3 = true := by decide +kernel
theorem s4_158 : segment r4 158 3 = true := by decide +kernel
theorem s4_161 : segment r4 161 3 = true := by decide +kernel
theorem s4_164 : segment r4 164 3 = true := by decide +kernel
theorem s4_167 : segment r4 167 3 = true := by decide +kernel
theorem s4_170 : segment r4 170 3 = true := by decide +kernel
theorem s4_173 : segment r4 173 3 = true := by decide +kernel
theorem s4_176 : segment r4 176 3 = true := by decide +kernel
theorem s4_179 : segment r4 179 3 = true := by decide +kernel
theorem s4_182 : segment r4 182 3 = true := by decide +kernel
theorem s4_185 : segment r4 185 3 = true := by decide +kernel
theorem s4_188 : segment r4 188 3 = true := by decide +kernel
theorem s4_191 : segment r4 191 4 = true := by decide +kernel
theorem checked4 : segment r4 0 195 = true :=
  (@segment_append r4 0 97 98 (@segment_append r4 0 48 49 (@segment_append r4 0 24 24 (@segment_append r4 0 12 12 (@segment_append r4 0 6 6 (@segment_append r4 0 3 3 s4_0 s4_3) (@segment_append r4 6 3 3 s4_6 s4_9)) (@segment_append r4 12 6 6 (@segment_append r4 12 3 3 s4_12 s4_15) (@segment_append r4 18 3 3 s4_18 s4_21))) (@segment_append r4 24 12 12 (@segment_append r4 24 6 6 (@segment_append r4 24 3 3 s4_24 s4_27) (@segment_append r4 30 3 3 s4_30 s4_33)) (@segment_append r4 36 6 6 (@segment_append r4 36 3 3 s4_36 s4_39) (@segment_append r4 42 3 3 s4_42 s4_45)))) (@segment_append r4 48 24 25 (@segment_append r4 48 12 12 (@segment_append r4 48 6 6 (@segment_append r4 48 3 3 s4_48 s4_51) (@segment_append r4 54 3 3 s4_54 s4_57)) (@segment_append r4 60 6 6 (@segment_append r4 60 3 3 s4_60 s4_63) (@segment_append r4 66 3 3 s4_66 s4_69))) (@segment_append r4 72 12 13 (@segment_append r4 72 6 6 (@segment_append r4 72 3 3 s4_72 s4_75) (@segment_append r4 78 3 3 s4_78 s4_81)) (@segment_append r4 84 6 7 (@segment_append r4 84 3 3 s4_84 s4_87) (@segment_append r4 90 3 4 s4_90 s4_93))))) (@segment_append r4 97 49 49 (@segment_append r4 97 24 25 (@segment_append r4 97 12 12 (@segment_append r4 97 6 6 (@segment_append r4 97 3 3 s4_97 s4_100) (@segment_append r4 103 3 3 s4_103 s4_106)) (@segment_append r4 109 6 6 (@segment_append r4 109 3 3 s4_109 s4_112) (@segment_append r4 115 3 3 s4_115 s4_118))) (@segment_append r4 121 12 13 (@segment_append r4 121 6 6 (@segment_append r4 121 3 3 s4_121 s4_124) (@segment_append r4 127 3 3 s4_127 s4_130)) (@segment_append r4 133 6 7 (@segment_append r4 133 3 3 s4_133 s4_136) (@segment_append r4 139 3 4 s4_139 s4_142)))) (@segment_append r4 146 24 25 (@segment_append r4 146 12 12 (@segment_append r4 146 6 6 (@segment_append r4 146 3 3 s4_146 s4_149) (@segment_append r4 152 3 3 s4_152 s4_155)) (@segment_append r4 158 6 6 (@segment_append r4 158 3 3 s4_158 s4_161) (@segment_append r4 164 3 3 s4_164 s4_167))) (@segment_append r4 170 12 13 (@segment_append r4 170 6 6 (@segment_append r4 170 3 3 s4_170 s4_173) (@segment_append r4 176 3 3 s4_176 s4_179)) (@segment_append r4 182 6 7 (@segment_append r4 182 3 3 s4_182 s4_185) (@segment_append r4 188 3 4 s4_188 s4_191))))))

def r5 := cell poly2 1445 13 14 (some 0) t5
theorem s5_0 : segment r5 0 2 = true := by decide +kernel
theorem s5_2 : segment r5 2 3 = true := by decide +kernel
theorem s5_5 : segment r5 5 3 = true := by decide +kernel
theorem s5_8 : segment r5 8 3 = true := by decide +kernel
theorem s5_11 : segment r5 11 2 = true := by decide +kernel
theorem s5_13 : segment r5 13 3 = true := by decide +kernel
theorem s5_16 : segment r5 16 3 = true := by decide +kernel
theorem s5_19 : segment r5 19 3 = true := by decide +kernel
theorem s5_22 : segment r5 22 2 = true := by decide +kernel
theorem s5_24 : segment r5 24 3 = true := by decide +kernel
theorem s5_27 : segment r5 27 3 = true := by decide +kernel
theorem s5_30 : segment r5 30 3 = true := by decide +kernel
theorem s5_33 : segment r5 33 3 = true := by decide +kernel
theorem s5_36 : segment r5 36 3 = true := by decide +kernel
theorem s5_39 : segment r5 39 3 = true := by decide +kernel
theorem s5_42 : segment r5 42 3 = true := by decide +kernel
theorem s5_45 : segment r5 45 2 = true := by decide +kernel
theorem s5_47 : segment r5 47 3 = true := by decide +kernel
theorem s5_50 : segment r5 50 3 = true := by decide +kernel
theorem s5_53 : segment r5 53 3 = true := by decide +kernel
theorem s5_56 : segment r5 56 3 = true := by decide +kernel
theorem s5_59 : segment r5 59 3 = true := by decide +kernel
theorem s5_62 : segment r5 62 3 = true := by decide +kernel
theorem s5_65 : segment r5 65 3 = true := by decide +kernel
theorem s5_68 : segment r5 68 2 = true := by decide +kernel
theorem s5_70 : segment r5 70 3 = true := by decide +kernel
theorem s5_73 : segment r5 73 3 = true := by decide +kernel
theorem s5_76 : segment r5 76 3 = true := by decide +kernel
theorem s5_79 : segment r5 79 3 = true := by decide +kernel
theorem s5_82 : segment r5 82 3 = true := by decide +kernel
theorem s5_85 : segment r5 85 3 = true := by decide +kernel
theorem s5_88 : segment r5 88 3 = true := by decide +kernel
theorem s5_91 : segment r5 91 2 = true := by decide +kernel
theorem s5_93 : segment r5 93 3 = true := by decide +kernel
theorem s5_96 : segment r5 96 3 = true := by decide +kernel
theorem s5_99 : segment r5 99 3 = true := by decide +kernel
theorem s5_102 : segment r5 102 2 = true := by decide +kernel
theorem s5_104 : segment r5 104 3 = true := by decide +kernel
theorem s5_107 : segment r5 107 3 = true := by decide +kernel
theorem s5_110 : segment r5 110 3 = true := by decide +kernel
theorem s5_113 : segment r5 113 2 = true := by decide +kernel
theorem s5_115 : segment r5 115 3 = true := by decide +kernel
theorem s5_118 : segment r5 118 3 = true := by decide +kernel
theorem s5_121 : segment r5 121 3 = true := by decide +kernel
theorem s5_124 : segment r5 124 3 = true := by decide +kernel
theorem s5_127 : segment r5 127 3 = true := by decide +kernel
theorem s5_130 : segment r5 130 3 = true := by decide +kernel
theorem s5_133 : segment r5 133 3 = true := by decide +kernel
theorem s5_136 : segment r5 136 2 = true := by decide +kernel
theorem s5_138 : segment r5 138 3 = true := by decide +kernel
theorem s5_141 : segment r5 141 3 = true := by decide +kernel
theorem s5_144 : segment r5 144 3 = true := by decide +kernel
theorem s5_147 : segment r5 147 3 = true := by decide +kernel
theorem s5_150 : segment r5 150 3 = true := by decide +kernel
theorem s5_153 : segment r5 153 3 = true := by decide +kernel
theorem s5_156 : segment r5 156 3 = true := by decide +kernel
theorem s5_159 : segment r5 159 2 = true := by decide +kernel
theorem s5_161 : segment r5 161 3 = true := by decide +kernel
theorem s5_164 : segment r5 164 3 = true := by decide +kernel
theorem s5_167 : segment r5 167 3 = true := by decide +kernel
theorem s5_170 : segment r5 170 3 = true := by decide +kernel
theorem s5_173 : segment r5 173 3 = true := by decide +kernel
theorem s5_176 : segment r5 176 3 = true := by decide +kernel
theorem s5_179 : segment r5 179 3 = true := by decide +kernel
theorem checked5 : segment r5 0 182 = true :=
  (@segment_append r5 0 91 91 (@segment_append r5 0 45 46 (@segment_append r5 0 22 23 (@segment_append r5 0 11 11 (@segment_append r5 0 5 6 (@segment_append r5 0 2 3 s5_0 s5_2) (@segment_append r5 5 3 3 s5_5 s5_8)) (@segment_append r5 11 5 6 (@segment_append r5 11 2 3 s5_11 s5_13) (@segment_append r5 16 3 3 s5_16 s5_19))) (@segment_append r5 22 11 12 (@segment_append r5 22 5 6 (@segment_append r5 22 2 3 s5_22 s5_24) (@segment_append r5 27 3 3 s5_27 s5_30)) (@segment_append r5 33 6 6 (@segment_append r5 33 3 3 s5_33 s5_36) (@segment_append r5 39 3 3 s5_39 s5_42)))) (@segment_append r5 45 23 23 (@segment_append r5 45 11 12 (@segment_append r5 45 5 6 (@segment_append r5 45 2 3 s5_45 s5_47) (@segment_append r5 50 3 3 s5_50 s5_53)) (@segment_append r5 56 6 6 (@segment_append r5 56 3 3 s5_56 s5_59) (@segment_append r5 62 3 3 s5_62 s5_65))) (@segment_append r5 68 11 12 (@segment_append r5 68 5 6 (@segment_append r5 68 2 3 s5_68 s5_70) (@segment_append r5 73 3 3 s5_73 s5_76)) (@segment_append r5 79 6 6 (@segment_append r5 79 3 3 s5_79 s5_82) (@segment_append r5 85 3 3 s5_85 s5_88))))) (@segment_append r5 91 45 46 (@segment_append r5 91 22 23 (@segment_append r5 91 11 11 (@segment_append r5 91 5 6 (@segment_append r5 91 2 3 s5_91 s5_93) (@segment_append r5 96 3 3 s5_96 s5_99)) (@segment_append r5 102 5 6 (@segment_append r5 102 2 3 s5_102 s5_104) (@segment_append r5 107 3 3 s5_107 s5_110))) (@segment_append r5 113 11 12 (@segment_append r5 113 5 6 (@segment_append r5 113 2 3 s5_113 s5_115) (@segment_append r5 118 3 3 s5_118 s5_121)) (@segment_append r5 124 6 6 (@segment_append r5 124 3 3 s5_124 s5_127) (@segment_append r5 130 3 3 s5_130 s5_133)))) (@segment_append r5 136 23 23 (@segment_append r5 136 11 12 (@segment_append r5 136 5 6 (@segment_append r5 136 2 3 s5_136 s5_138) (@segment_append r5 141 3 3 s5_141 s5_144)) (@segment_append r5 147 6 6 (@segment_append r5 147 3 3 s5_147 s5_150) (@segment_append r5 153 3 3 s5_153 s5_156))) (@segment_append r5 159 11 12 (@segment_append r5 159 5 6 (@segment_append r5 159 2 3 s5_159 s5_161) (@segment_append r5 164 3 3 s5_164 s5_167)) (@segment_append r5 170 6 6 (@segment_append r5 170 3 3 s5_170 s5_173) (@segment_append r5 176 3 3 s5_176 s5_179))))))

def r6 := cell poly2 1445 13 14 (some 1) t6
theorem s6_0 : segment r6 0 2 = true := by decide +kernel
theorem s6_2 : segment r6 2 3 = true := by decide +kernel
theorem s6_5 : segment r6 5 3 = true := by decide +kernel
theorem s6_8 : segment r6 8 3 = true := by decide +kernel
theorem s6_11 : segment r6 11 2 = true := by decide +kernel
theorem s6_13 : segment r6 13 3 = true := by decide +kernel
theorem s6_16 : segment r6 16 3 = true := by decide +kernel
theorem s6_19 : segment r6 19 3 = true := by decide +kernel
theorem s6_22 : segment r6 22 2 = true := by decide +kernel
theorem s6_24 : segment r6 24 3 = true := by decide +kernel
theorem s6_27 : segment r6 27 3 = true := by decide +kernel
theorem s6_30 : segment r6 30 3 = true := by decide +kernel
theorem s6_33 : segment r6 33 3 = true := by decide +kernel
theorem s6_36 : segment r6 36 3 = true := by decide +kernel
theorem s6_39 : segment r6 39 3 = true := by decide +kernel
theorem s6_42 : segment r6 42 3 = true := by decide +kernel
theorem s6_45 : segment r6 45 2 = true := by decide +kernel
theorem s6_47 : segment r6 47 3 = true := by decide +kernel
theorem s6_50 : segment r6 50 3 = true := by decide +kernel
theorem s6_53 : segment r6 53 3 = true := by decide +kernel
theorem s6_56 : segment r6 56 3 = true := by decide +kernel
theorem s6_59 : segment r6 59 3 = true := by decide +kernel
theorem s6_62 : segment r6 62 3 = true := by decide +kernel
theorem s6_65 : segment r6 65 3 = true := by decide +kernel
theorem s6_68 : segment r6 68 2 = true := by decide +kernel
theorem s6_70 : segment r6 70 3 = true := by decide +kernel
theorem s6_73 : segment r6 73 3 = true := by decide +kernel
theorem s6_76 : segment r6 76 3 = true := by decide +kernel
theorem s6_79 : segment r6 79 3 = true := by decide +kernel
theorem s6_82 : segment r6 82 3 = true := by decide +kernel
theorem s6_85 : segment r6 85 3 = true := by decide +kernel
theorem s6_88 : segment r6 88 3 = true := by decide +kernel
theorem s6_91 : segment r6 91 2 = true := by decide +kernel
theorem s6_93 : segment r6 93 3 = true := by decide +kernel
theorem s6_96 : segment r6 96 3 = true := by decide +kernel
theorem s6_99 : segment r6 99 3 = true := by decide +kernel
theorem s6_102 : segment r6 102 2 = true := by decide +kernel
theorem s6_104 : segment r6 104 3 = true := by decide +kernel
theorem s6_107 : segment r6 107 3 = true := by decide +kernel
theorem s6_110 : segment r6 110 3 = true := by decide +kernel
theorem s6_113 : segment r6 113 2 = true := by decide +kernel
theorem s6_115 : segment r6 115 3 = true := by decide +kernel
theorem s6_118 : segment r6 118 3 = true := by decide +kernel
theorem s6_121 : segment r6 121 3 = true := by decide +kernel
theorem s6_124 : segment r6 124 3 = true := by decide +kernel
theorem s6_127 : segment r6 127 3 = true := by decide +kernel
theorem s6_130 : segment r6 130 3 = true := by decide +kernel
theorem s6_133 : segment r6 133 3 = true := by decide +kernel
theorem s6_136 : segment r6 136 2 = true := by decide +kernel
theorem s6_138 : segment r6 138 3 = true := by decide +kernel
theorem s6_141 : segment r6 141 3 = true := by decide +kernel
theorem s6_144 : segment r6 144 3 = true := by decide +kernel
theorem s6_147 : segment r6 147 3 = true := by decide +kernel
theorem s6_150 : segment r6 150 3 = true := by decide +kernel
theorem s6_153 : segment r6 153 3 = true := by decide +kernel
theorem s6_156 : segment r6 156 3 = true := by decide +kernel
theorem s6_159 : segment r6 159 2 = true := by decide +kernel
theorem s6_161 : segment r6 161 3 = true := by decide +kernel
theorem s6_164 : segment r6 164 3 = true := by decide +kernel
theorem s6_167 : segment r6 167 3 = true := by decide +kernel
theorem s6_170 : segment r6 170 3 = true := by decide +kernel
theorem s6_173 : segment r6 173 3 = true := by decide +kernel
theorem s6_176 : segment r6 176 3 = true := by decide +kernel
theorem s6_179 : segment r6 179 3 = true := by decide +kernel
theorem checked6 : segment r6 0 182 = true :=
  (@segment_append r6 0 91 91 (@segment_append r6 0 45 46 (@segment_append r6 0 22 23 (@segment_append r6 0 11 11 (@segment_append r6 0 5 6 (@segment_append r6 0 2 3 s6_0 s6_2) (@segment_append r6 5 3 3 s6_5 s6_8)) (@segment_append r6 11 5 6 (@segment_append r6 11 2 3 s6_11 s6_13) (@segment_append r6 16 3 3 s6_16 s6_19))) (@segment_append r6 22 11 12 (@segment_append r6 22 5 6 (@segment_append r6 22 2 3 s6_22 s6_24) (@segment_append r6 27 3 3 s6_27 s6_30)) (@segment_append r6 33 6 6 (@segment_append r6 33 3 3 s6_33 s6_36) (@segment_append r6 39 3 3 s6_39 s6_42)))) (@segment_append r6 45 23 23 (@segment_append r6 45 11 12 (@segment_append r6 45 5 6 (@segment_append r6 45 2 3 s6_45 s6_47) (@segment_append r6 50 3 3 s6_50 s6_53)) (@segment_append r6 56 6 6 (@segment_append r6 56 3 3 s6_56 s6_59) (@segment_append r6 62 3 3 s6_62 s6_65))) (@segment_append r6 68 11 12 (@segment_append r6 68 5 6 (@segment_append r6 68 2 3 s6_68 s6_70) (@segment_append r6 73 3 3 s6_73 s6_76)) (@segment_append r6 79 6 6 (@segment_append r6 79 3 3 s6_79 s6_82) (@segment_append r6 85 3 3 s6_85 s6_88))))) (@segment_append r6 91 45 46 (@segment_append r6 91 22 23 (@segment_append r6 91 11 11 (@segment_append r6 91 5 6 (@segment_append r6 91 2 3 s6_91 s6_93) (@segment_append r6 96 3 3 s6_96 s6_99)) (@segment_append r6 102 5 6 (@segment_append r6 102 2 3 s6_102 s6_104) (@segment_append r6 107 3 3 s6_107 s6_110))) (@segment_append r6 113 11 12 (@segment_append r6 113 5 6 (@segment_append r6 113 2 3 s6_113 s6_115) (@segment_append r6 118 3 3 s6_118 s6_121)) (@segment_append r6 124 6 6 (@segment_append r6 124 3 3 s6_124 s6_127) (@segment_append r6 130 3 3 s6_130 s6_133)))) (@segment_append r6 136 23 23 (@segment_append r6 136 11 12 (@segment_append r6 136 5 6 (@segment_append r6 136 2 3 s6_136 s6_138) (@segment_append r6 141 3 3 s6_141 s6_144)) (@segment_append r6 147 6 6 (@segment_append r6 147 3 3 s6_147 s6_150) (@segment_append r6 153 3 3 s6_153 s6_156))) (@segment_append r6 159 11 12 (@segment_append r6 159 5 6 (@segment_append r6 159 2 3 s6_159 s6_161) (@segment_append r6 164 3 3 s6_164 s6_167)) (@segment_append r6 170 6 6 (@segment_append r6 170 3 3 s6_170 s6_173) (@segment_append r6 176 3 3 s6_176 s6_179))))))

def r7 := cell poly2 1445 13 14 (some 2) t7
theorem s7_0 : segment r7 0 2 = true := by decide +kernel
theorem s7_2 : segment r7 2 3 = true := by decide +kernel
theorem s7_5 : segment r7 5 3 = true := by decide +kernel
theorem s7_8 : segment r7 8 3 = true := by decide +kernel
theorem s7_11 : segment r7 11 2 = true := by decide +kernel
theorem s7_13 : segment r7 13 3 = true := by decide +kernel
theorem s7_16 : segment r7 16 3 = true := by decide +kernel
theorem s7_19 : segment r7 19 3 = true := by decide +kernel
theorem s7_22 : segment r7 22 2 = true := by decide +kernel
theorem s7_24 : segment r7 24 3 = true := by decide +kernel
theorem s7_27 : segment r7 27 3 = true := by decide +kernel
theorem s7_30 : segment r7 30 3 = true := by decide +kernel
theorem s7_33 : segment r7 33 3 = true := by decide +kernel
theorem s7_36 : segment r7 36 3 = true := by decide +kernel
theorem s7_39 : segment r7 39 3 = true := by decide +kernel
theorem s7_42 : segment r7 42 3 = true := by decide +kernel
theorem s7_45 : segment r7 45 2 = true := by decide +kernel
theorem s7_47 : segment r7 47 3 = true := by decide +kernel
theorem s7_50 : segment r7 50 3 = true := by decide +kernel
theorem s7_53 : segment r7 53 3 = true := by decide +kernel
theorem s7_56 : segment r7 56 3 = true := by decide +kernel
theorem s7_59 : segment r7 59 3 = true := by decide +kernel
theorem s7_62 : segment r7 62 3 = true := by decide +kernel
theorem s7_65 : segment r7 65 3 = true := by decide +kernel
theorem s7_68 : segment r7 68 2 = true := by decide +kernel
theorem s7_70 : segment r7 70 3 = true := by decide +kernel
theorem s7_73 : segment r7 73 3 = true := by decide +kernel
theorem s7_76 : segment r7 76 3 = true := by decide +kernel
theorem s7_79 : segment r7 79 3 = true := by decide +kernel
theorem s7_82 : segment r7 82 3 = true := by decide +kernel
theorem s7_85 : segment r7 85 3 = true := by decide +kernel
theorem s7_88 : segment r7 88 3 = true := by decide +kernel
theorem s7_91 : segment r7 91 2 = true := by decide +kernel
theorem s7_93 : segment r7 93 3 = true := by decide +kernel
theorem s7_96 : segment r7 96 3 = true := by decide +kernel
theorem s7_99 : segment r7 99 3 = true := by decide +kernel
theorem s7_102 : segment r7 102 2 = true := by decide +kernel
theorem s7_104 : segment r7 104 3 = true := by decide +kernel
theorem s7_107 : segment r7 107 3 = true := by decide +kernel
theorem s7_110 : segment r7 110 3 = true := by decide +kernel
theorem s7_113 : segment r7 113 2 = true := by decide +kernel
theorem s7_115 : segment r7 115 3 = true := by decide +kernel
theorem s7_118 : segment r7 118 3 = true := by decide +kernel
theorem s7_121 : segment r7 121 3 = true := by decide +kernel
theorem s7_124 : segment r7 124 3 = true := by decide +kernel
theorem s7_127 : segment r7 127 3 = true := by decide +kernel
theorem s7_130 : segment r7 130 3 = true := by decide +kernel
theorem s7_133 : segment r7 133 3 = true := by decide +kernel
theorem s7_136 : segment r7 136 2 = true := by decide +kernel
theorem s7_138 : segment r7 138 3 = true := by decide +kernel
theorem s7_141 : segment r7 141 3 = true := by decide +kernel
theorem s7_144 : segment r7 144 3 = true := by decide +kernel
theorem s7_147 : segment r7 147 3 = true := by decide +kernel
theorem s7_150 : segment r7 150 3 = true := by decide +kernel
theorem s7_153 : segment r7 153 3 = true := by decide +kernel
theorem s7_156 : segment r7 156 3 = true := by decide +kernel
theorem s7_159 : segment r7 159 2 = true := by decide +kernel
theorem s7_161 : segment r7 161 3 = true := by decide +kernel
theorem s7_164 : segment r7 164 3 = true := by decide +kernel
theorem s7_167 : segment r7 167 3 = true := by decide +kernel
theorem s7_170 : segment r7 170 3 = true := by decide +kernel
theorem s7_173 : segment r7 173 3 = true := by decide +kernel
theorem s7_176 : segment r7 176 3 = true := by decide +kernel
theorem s7_179 : segment r7 179 3 = true := by decide +kernel
theorem checked7 : segment r7 0 182 = true :=
  (@segment_append r7 0 91 91 (@segment_append r7 0 45 46 (@segment_append r7 0 22 23 (@segment_append r7 0 11 11 (@segment_append r7 0 5 6 (@segment_append r7 0 2 3 s7_0 s7_2) (@segment_append r7 5 3 3 s7_5 s7_8)) (@segment_append r7 11 5 6 (@segment_append r7 11 2 3 s7_11 s7_13) (@segment_append r7 16 3 3 s7_16 s7_19))) (@segment_append r7 22 11 12 (@segment_append r7 22 5 6 (@segment_append r7 22 2 3 s7_22 s7_24) (@segment_append r7 27 3 3 s7_27 s7_30)) (@segment_append r7 33 6 6 (@segment_append r7 33 3 3 s7_33 s7_36) (@segment_append r7 39 3 3 s7_39 s7_42)))) (@segment_append r7 45 23 23 (@segment_append r7 45 11 12 (@segment_append r7 45 5 6 (@segment_append r7 45 2 3 s7_45 s7_47) (@segment_append r7 50 3 3 s7_50 s7_53)) (@segment_append r7 56 6 6 (@segment_append r7 56 3 3 s7_56 s7_59) (@segment_append r7 62 3 3 s7_62 s7_65))) (@segment_append r7 68 11 12 (@segment_append r7 68 5 6 (@segment_append r7 68 2 3 s7_68 s7_70) (@segment_append r7 73 3 3 s7_73 s7_76)) (@segment_append r7 79 6 6 (@segment_append r7 79 3 3 s7_79 s7_82) (@segment_append r7 85 3 3 s7_85 s7_88))))) (@segment_append r7 91 45 46 (@segment_append r7 91 22 23 (@segment_append r7 91 11 11 (@segment_append r7 91 5 6 (@segment_append r7 91 2 3 s7_91 s7_93) (@segment_append r7 96 3 3 s7_96 s7_99)) (@segment_append r7 102 5 6 (@segment_append r7 102 2 3 s7_102 s7_104) (@segment_append r7 107 3 3 s7_107 s7_110))) (@segment_append r7 113 11 12 (@segment_append r7 113 5 6 (@segment_append r7 113 2 3 s7_113 s7_115) (@segment_append r7 118 3 3 s7_118 s7_121)) (@segment_append r7 124 6 6 (@segment_append r7 124 3 3 s7_124 s7_127) (@segment_append r7 130 3 3 s7_130 s7_133)))) (@segment_append r7 136 23 23 (@segment_append r7 136 11 12 (@segment_append r7 136 5 6 (@segment_append r7 136 2 3 s7_136 s7_138) (@segment_append r7 141 3 3 s7_141 s7_144)) (@segment_append r7 147 6 6 (@segment_append r7 147 3 3 s7_147 s7_150) (@segment_append r7 153 3 3 s7_153 s7_156))) (@segment_append r7 159 11 12 (@segment_append r7 159 5 6 (@segment_append r7 159 2 3 s7_159 s7_161) (@segment_append r7 164 3 3 s7_164 s7_167)) (@segment_append r7 170 6 6 (@segment_append r7 170 3 3 s7_170 s7_173) (@segment_append r7 176 3 3 s7_176 s7_179))))))

def r8 := cell poly2 1445 13 14 (some 3) t8
theorem s8_0 : segment r8 0 2 = true := by decide +kernel
theorem s8_2 : segment r8 2 3 = true := by decide +kernel
theorem s8_5 : segment r8 5 3 = true := by decide +kernel
theorem s8_8 : segment r8 8 3 = true := by decide +kernel
theorem s8_11 : segment r8 11 2 = true := by decide +kernel
theorem s8_13 : segment r8 13 3 = true := by decide +kernel
theorem s8_16 : segment r8 16 3 = true := by decide +kernel
theorem s8_19 : segment r8 19 3 = true := by decide +kernel
theorem s8_22 : segment r8 22 2 = true := by decide +kernel
theorem s8_24 : segment r8 24 3 = true := by decide +kernel
theorem s8_27 : segment r8 27 3 = true := by decide +kernel
theorem s8_30 : segment r8 30 3 = true := by decide +kernel
theorem s8_33 : segment r8 33 3 = true := by decide +kernel
theorem s8_36 : segment r8 36 3 = true := by decide +kernel
theorem s8_39 : segment r8 39 3 = true := by decide +kernel
theorem s8_42 : segment r8 42 3 = true := by decide +kernel
theorem s8_45 : segment r8 45 2 = true := by decide +kernel
theorem s8_47 : segment r8 47 3 = true := by decide +kernel
theorem s8_50 : segment r8 50 3 = true := by decide +kernel
theorem s8_53 : segment r8 53 3 = true := by decide +kernel
theorem s8_56 : segment r8 56 3 = true := by decide +kernel
theorem s8_59 : segment r8 59 3 = true := by decide +kernel
theorem s8_62 : segment r8 62 3 = true := by decide +kernel
theorem s8_65 : segment r8 65 3 = true := by decide +kernel
theorem s8_68 : segment r8 68 2 = true := by decide +kernel
theorem s8_70 : segment r8 70 3 = true := by decide +kernel
theorem s8_73 : segment r8 73 3 = true := by decide +kernel
theorem s8_76 : segment r8 76 3 = true := by decide +kernel
theorem s8_79 : segment r8 79 3 = true := by decide +kernel
theorem s8_82 : segment r8 82 3 = true := by decide +kernel
theorem s8_85 : segment r8 85 3 = true := by decide +kernel
theorem s8_88 : segment r8 88 3 = true := by decide +kernel
theorem s8_91 : segment r8 91 2 = true := by decide +kernel
theorem s8_93 : segment r8 93 3 = true := by decide +kernel
theorem s8_96 : segment r8 96 3 = true := by decide +kernel
theorem s8_99 : segment r8 99 3 = true := by decide +kernel
theorem s8_102 : segment r8 102 2 = true := by decide +kernel
theorem s8_104 : segment r8 104 3 = true := by decide +kernel
theorem s8_107 : segment r8 107 3 = true := by decide +kernel
theorem s8_110 : segment r8 110 3 = true := by decide +kernel
theorem s8_113 : segment r8 113 2 = true := by decide +kernel
theorem s8_115 : segment r8 115 3 = true := by decide +kernel
theorem s8_118 : segment r8 118 3 = true := by decide +kernel
theorem s8_121 : segment r8 121 3 = true := by decide +kernel
theorem s8_124 : segment r8 124 3 = true := by decide +kernel
theorem s8_127 : segment r8 127 3 = true := by decide +kernel
theorem s8_130 : segment r8 130 3 = true := by decide +kernel
theorem s8_133 : segment r8 133 3 = true := by decide +kernel
theorem s8_136 : segment r8 136 2 = true := by decide +kernel
theorem s8_138 : segment r8 138 3 = true := by decide +kernel
theorem s8_141 : segment r8 141 3 = true := by decide +kernel
theorem s8_144 : segment r8 144 3 = true := by decide +kernel
theorem s8_147 : segment r8 147 3 = true := by decide +kernel
theorem s8_150 : segment r8 150 3 = true := by decide +kernel
theorem s8_153 : segment r8 153 3 = true := by decide +kernel
theorem s8_156 : segment r8 156 3 = true := by decide +kernel
theorem s8_159 : segment r8 159 2 = true := by decide +kernel
theorem s8_161 : segment r8 161 3 = true := by decide +kernel
theorem s8_164 : segment r8 164 3 = true := by decide +kernel
theorem s8_167 : segment r8 167 3 = true := by decide +kernel
theorem s8_170 : segment r8 170 3 = true := by decide +kernel
theorem s8_173 : segment r8 173 3 = true := by decide +kernel
theorem s8_176 : segment r8 176 3 = true := by decide +kernel
theorem s8_179 : segment r8 179 3 = true := by decide +kernel
theorem checked8 : segment r8 0 182 = true :=
  (@segment_append r8 0 91 91 (@segment_append r8 0 45 46 (@segment_append r8 0 22 23 (@segment_append r8 0 11 11 (@segment_append r8 0 5 6 (@segment_append r8 0 2 3 s8_0 s8_2) (@segment_append r8 5 3 3 s8_5 s8_8)) (@segment_append r8 11 5 6 (@segment_append r8 11 2 3 s8_11 s8_13) (@segment_append r8 16 3 3 s8_16 s8_19))) (@segment_append r8 22 11 12 (@segment_append r8 22 5 6 (@segment_append r8 22 2 3 s8_22 s8_24) (@segment_append r8 27 3 3 s8_27 s8_30)) (@segment_append r8 33 6 6 (@segment_append r8 33 3 3 s8_33 s8_36) (@segment_append r8 39 3 3 s8_39 s8_42)))) (@segment_append r8 45 23 23 (@segment_append r8 45 11 12 (@segment_append r8 45 5 6 (@segment_append r8 45 2 3 s8_45 s8_47) (@segment_append r8 50 3 3 s8_50 s8_53)) (@segment_append r8 56 6 6 (@segment_append r8 56 3 3 s8_56 s8_59) (@segment_append r8 62 3 3 s8_62 s8_65))) (@segment_append r8 68 11 12 (@segment_append r8 68 5 6 (@segment_append r8 68 2 3 s8_68 s8_70) (@segment_append r8 73 3 3 s8_73 s8_76)) (@segment_append r8 79 6 6 (@segment_append r8 79 3 3 s8_79 s8_82) (@segment_append r8 85 3 3 s8_85 s8_88))))) (@segment_append r8 91 45 46 (@segment_append r8 91 22 23 (@segment_append r8 91 11 11 (@segment_append r8 91 5 6 (@segment_append r8 91 2 3 s8_91 s8_93) (@segment_append r8 96 3 3 s8_96 s8_99)) (@segment_append r8 102 5 6 (@segment_append r8 102 2 3 s8_102 s8_104) (@segment_append r8 107 3 3 s8_107 s8_110))) (@segment_append r8 113 11 12 (@segment_append r8 113 5 6 (@segment_append r8 113 2 3 s8_113 s8_115) (@segment_append r8 118 3 3 s8_118 s8_121)) (@segment_append r8 124 6 6 (@segment_append r8 124 3 3 s8_124 s8_127) (@segment_append r8 130 3 3 s8_130 s8_133)))) (@segment_append r8 136 23 23 (@segment_append r8 136 11 12 (@segment_append r8 136 5 6 (@segment_append r8 136 2 3 s8_136 s8_138) (@segment_append r8 141 3 3 s8_141 s8_144)) (@segment_append r8 147 6 6 (@segment_append r8 147 3 3 s8_147 s8_150) (@segment_append r8 153 3 3 s8_153 s8_156))) (@segment_append r8 159 11 12 (@segment_append r8 159 5 6 (@segment_append r8 159 2 3 s8_159 s8_161) (@segment_append r8 164 3 3 s8_164 s8_167)) (@segment_append r8 170 6 6 (@segment_append r8 170 3 3 s8_170 s8_173) (@segment_append r8 176 3 3 s8_176 s8_179))))))

def r9 := cell poly3 2025 13 15 none t9
theorem s9_0 : segment r9 0 3 = true := by decide +kernel
theorem s9_3 : segment r9 3 3 = true := by decide +kernel
theorem s9_6 : segment r9 6 3 = true := by decide +kernel
theorem s9_9 : segment r9 9 3 = true := by decide +kernel
theorem s9_12 : segment r9 12 3 = true := by decide +kernel
theorem s9_15 : segment r9 15 3 = true := by decide +kernel
theorem s9_18 : segment r9 18 3 = true := by decide +kernel
theorem s9_21 : segment r9 21 3 = true := by decide +kernel
theorem s9_24 : segment r9 24 3 = true := by decide +kernel
theorem s9_27 : segment r9 27 3 = true := by decide +kernel
theorem s9_30 : segment r9 30 3 = true := by decide +kernel
theorem s9_33 : segment r9 33 3 = true := by decide +kernel
theorem s9_36 : segment r9 36 3 = true := by decide +kernel
theorem s9_39 : segment r9 39 3 = true := by decide +kernel
theorem s9_42 : segment r9 42 3 = true := by decide +kernel
theorem s9_45 : segment r9 45 3 = true := by decide +kernel
theorem s9_48 : segment r9 48 3 = true := by decide +kernel
theorem s9_51 : segment r9 51 3 = true := by decide +kernel
theorem s9_54 : segment r9 54 3 = true := by decide +kernel
theorem s9_57 : segment r9 57 3 = true := by decide +kernel
theorem s9_60 : segment r9 60 3 = true := by decide +kernel
theorem s9_63 : segment r9 63 3 = true := by decide +kernel
theorem s9_66 : segment r9 66 3 = true := by decide +kernel
theorem s9_69 : segment r9 69 3 = true := by decide +kernel
theorem s9_72 : segment r9 72 3 = true := by decide +kernel
theorem s9_75 : segment r9 75 3 = true := by decide +kernel
theorem s9_78 : segment r9 78 3 = true := by decide +kernel
theorem s9_81 : segment r9 81 3 = true := by decide +kernel
theorem s9_84 : segment r9 84 3 = true := by decide +kernel
theorem s9_87 : segment r9 87 3 = true := by decide +kernel
theorem s9_90 : segment r9 90 3 = true := by decide +kernel
theorem s9_93 : segment r9 93 4 = true := by decide +kernel
theorem s9_97 : segment r9 97 3 = true := by decide +kernel
theorem s9_100 : segment r9 100 3 = true := by decide +kernel
theorem s9_103 : segment r9 103 3 = true := by decide +kernel
theorem s9_106 : segment r9 106 3 = true := by decide +kernel
theorem s9_109 : segment r9 109 3 = true := by decide +kernel
theorem s9_112 : segment r9 112 3 = true := by decide +kernel
theorem s9_115 : segment r9 115 3 = true := by decide +kernel
theorem s9_118 : segment r9 118 3 = true := by decide +kernel
theorem s9_121 : segment r9 121 3 = true := by decide +kernel
theorem s9_124 : segment r9 124 3 = true := by decide +kernel
theorem s9_127 : segment r9 127 3 = true := by decide +kernel
theorem s9_130 : segment r9 130 3 = true := by decide +kernel
theorem s9_133 : segment r9 133 3 = true := by decide +kernel
theorem s9_136 : segment r9 136 3 = true := by decide +kernel
theorem s9_139 : segment r9 139 3 = true := by decide +kernel
theorem s9_142 : segment r9 142 4 = true := by decide +kernel
theorem s9_146 : segment r9 146 3 = true := by decide +kernel
theorem s9_149 : segment r9 149 3 = true := by decide +kernel
theorem s9_152 : segment r9 152 3 = true := by decide +kernel
theorem s9_155 : segment r9 155 3 = true := by decide +kernel
theorem s9_158 : segment r9 158 3 = true := by decide +kernel
theorem s9_161 : segment r9 161 3 = true := by decide +kernel
theorem s9_164 : segment r9 164 3 = true := by decide +kernel
theorem s9_167 : segment r9 167 3 = true := by decide +kernel
theorem s9_170 : segment r9 170 3 = true := by decide +kernel
theorem s9_173 : segment r9 173 3 = true := by decide +kernel
theorem s9_176 : segment r9 176 3 = true := by decide +kernel
theorem s9_179 : segment r9 179 3 = true := by decide +kernel
theorem s9_182 : segment r9 182 3 = true := by decide +kernel
theorem s9_185 : segment r9 185 3 = true := by decide +kernel
theorem s9_188 : segment r9 188 3 = true := by decide +kernel
theorem s9_191 : segment r9 191 4 = true := by decide +kernel
theorem checked9 : segment r9 0 195 = true :=
  (@segment_append r9 0 97 98 (@segment_append r9 0 48 49 (@segment_append r9 0 24 24 (@segment_append r9 0 12 12 (@segment_append r9 0 6 6 (@segment_append r9 0 3 3 s9_0 s9_3) (@segment_append r9 6 3 3 s9_6 s9_9)) (@segment_append r9 12 6 6 (@segment_append r9 12 3 3 s9_12 s9_15) (@segment_append r9 18 3 3 s9_18 s9_21))) (@segment_append r9 24 12 12 (@segment_append r9 24 6 6 (@segment_append r9 24 3 3 s9_24 s9_27) (@segment_append r9 30 3 3 s9_30 s9_33)) (@segment_append r9 36 6 6 (@segment_append r9 36 3 3 s9_36 s9_39) (@segment_append r9 42 3 3 s9_42 s9_45)))) (@segment_append r9 48 24 25 (@segment_append r9 48 12 12 (@segment_append r9 48 6 6 (@segment_append r9 48 3 3 s9_48 s9_51) (@segment_append r9 54 3 3 s9_54 s9_57)) (@segment_append r9 60 6 6 (@segment_append r9 60 3 3 s9_60 s9_63) (@segment_append r9 66 3 3 s9_66 s9_69))) (@segment_append r9 72 12 13 (@segment_append r9 72 6 6 (@segment_append r9 72 3 3 s9_72 s9_75) (@segment_append r9 78 3 3 s9_78 s9_81)) (@segment_append r9 84 6 7 (@segment_append r9 84 3 3 s9_84 s9_87) (@segment_append r9 90 3 4 s9_90 s9_93))))) (@segment_append r9 97 49 49 (@segment_append r9 97 24 25 (@segment_append r9 97 12 12 (@segment_append r9 97 6 6 (@segment_append r9 97 3 3 s9_97 s9_100) (@segment_append r9 103 3 3 s9_103 s9_106)) (@segment_append r9 109 6 6 (@segment_append r9 109 3 3 s9_109 s9_112) (@segment_append r9 115 3 3 s9_115 s9_118))) (@segment_append r9 121 12 13 (@segment_append r9 121 6 6 (@segment_append r9 121 3 3 s9_121 s9_124) (@segment_append r9 127 3 3 s9_127 s9_130)) (@segment_append r9 133 6 7 (@segment_append r9 133 3 3 s9_133 s9_136) (@segment_append r9 139 3 4 s9_139 s9_142)))) (@segment_append r9 146 24 25 (@segment_append r9 146 12 12 (@segment_append r9 146 6 6 (@segment_append r9 146 3 3 s9_146 s9_149) (@segment_append r9 152 3 3 s9_152 s9_155)) (@segment_append r9 158 6 6 (@segment_append r9 158 3 3 s9_158 s9_161) (@segment_append r9 164 3 3 s9_164 s9_167))) (@segment_append r9 170 12 13 (@segment_append r9 170 6 6 (@segment_append r9 170 3 3 s9_170 s9_173) (@segment_append r9 176 3 3 s9_176 s9_179)) (@segment_append r9 182 6 7 (@segment_append r9 182 3 3 s9_182 s9_185) (@segment_append r9 188 3 4 s9_188 s9_191))))))

def r10 := cell poly3 2025 13 14 (some 0) t10
theorem s10_0 : segment r10 0 2 = true := by decide +kernel
theorem s10_2 : segment r10 2 3 = true := by decide +kernel
theorem s10_5 : segment r10 5 3 = true := by decide +kernel
theorem s10_8 : segment r10 8 3 = true := by decide +kernel
theorem s10_11 : segment r10 11 2 = true := by decide +kernel
theorem s10_13 : segment r10 13 3 = true := by decide +kernel
theorem s10_16 : segment r10 16 3 = true := by decide +kernel
theorem s10_19 : segment r10 19 3 = true := by decide +kernel
theorem s10_22 : segment r10 22 2 = true := by decide +kernel
theorem s10_24 : segment r10 24 3 = true := by decide +kernel
theorem s10_27 : segment r10 27 3 = true := by decide +kernel
theorem s10_30 : segment r10 30 3 = true := by decide +kernel
theorem s10_33 : segment r10 33 3 = true := by decide +kernel
theorem s10_36 : segment r10 36 3 = true := by decide +kernel
theorem s10_39 : segment r10 39 3 = true := by decide +kernel
theorem s10_42 : segment r10 42 3 = true := by decide +kernel
theorem s10_45 : segment r10 45 2 = true := by decide +kernel
theorem s10_47 : segment r10 47 3 = true := by decide +kernel
theorem s10_50 : segment r10 50 3 = true := by decide +kernel
theorem s10_53 : segment r10 53 3 = true := by decide +kernel
theorem s10_56 : segment r10 56 3 = true := by decide +kernel
theorem s10_59 : segment r10 59 3 = true := by decide +kernel
theorem s10_62 : segment r10 62 3 = true := by decide +kernel
theorem s10_65 : segment r10 65 3 = true := by decide +kernel
theorem s10_68 : segment r10 68 2 = true := by decide +kernel
theorem s10_70 : segment r10 70 3 = true := by decide +kernel
theorem s10_73 : segment r10 73 3 = true := by decide +kernel
theorem s10_76 : segment r10 76 3 = true := by decide +kernel
theorem s10_79 : segment r10 79 3 = true := by decide +kernel
theorem s10_82 : segment r10 82 3 = true := by decide +kernel
theorem s10_85 : segment r10 85 3 = true := by decide +kernel
theorem s10_88 : segment r10 88 3 = true := by decide +kernel
theorem s10_91 : segment r10 91 2 = true := by decide +kernel
theorem s10_93 : segment r10 93 3 = true := by decide +kernel
theorem s10_96 : segment r10 96 3 = true := by decide +kernel
theorem s10_99 : segment r10 99 3 = true := by decide +kernel
theorem s10_102 : segment r10 102 2 = true := by decide +kernel
theorem s10_104 : segment r10 104 3 = true := by decide +kernel
theorem s10_107 : segment r10 107 3 = true := by decide +kernel
theorem s10_110 : segment r10 110 3 = true := by decide +kernel
theorem s10_113 : segment r10 113 2 = true := by decide +kernel
theorem s10_115 : segment r10 115 3 = true := by decide +kernel
theorem s10_118 : segment r10 118 3 = true := by decide +kernel
theorem s10_121 : segment r10 121 3 = true := by decide +kernel
theorem s10_124 : segment r10 124 3 = true := by decide +kernel
theorem s10_127 : segment r10 127 3 = true := by decide +kernel
theorem s10_130 : segment r10 130 3 = true := by decide +kernel
theorem s10_133 : segment r10 133 3 = true := by decide +kernel
theorem s10_136 : segment r10 136 2 = true := by decide +kernel
theorem s10_138 : segment r10 138 3 = true := by decide +kernel
theorem s10_141 : segment r10 141 3 = true := by decide +kernel
theorem s10_144 : segment r10 144 3 = true := by decide +kernel
theorem s10_147 : segment r10 147 3 = true := by decide +kernel
theorem s10_150 : segment r10 150 3 = true := by decide +kernel
theorem s10_153 : segment r10 153 3 = true := by decide +kernel
theorem s10_156 : segment r10 156 3 = true := by decide +kernel
theorem s10_159 : segment r10 159 2 = true := by decide +kernel
theorem s10_161 : segment r10 161 3 = true := by decide +kernel
theorem s10_164 : segment r10 164 3 = true := by decide +kernel
theorem s10_167 : segment r10 167 3 = true := by decide +kernel
theorem s10_170 : segment r10 170 3 = true := by decide +kernel
theorem s10_173 : segment r10 173 3 = true := by decide +kernel
theorem s10_176 : segment r10 176 3 = true := by decide +kernel
theorem s10_179 : segment r10 179 3 = true := by decide +kernel
theorem checked10 : segment r10 0 182 = true :=
  (@segment_append r10 0 91 91 (@segment_append r10 0 45 46 (@segment_append r10 0 22 23 (@segment_append r10 0 11 11 (@segment_append r10 0 5 6 (@segment_append r10 0 2 3 s10_0 s10_2) (@segment_append r10 5 3 3 s10_5 s10_8)) (@segment_append r10 11 5 6 (@segment_append r10 11 2 3 s10_11 s10_13) (@segment_append r10 16 3 3 s10_16 s10_19))) (@segment_append r10 22 11 12 (@segment_append r10 22 5 6 (@segment_append r10 22 2 3 s10_22 s10_24) (@segment_append r10 27 3 3 s10_27 s10_30)) (@segment_append r10 33 6 6 (@segment_append r10 33 3 3 s10_33 s10_36) (@segment_append r10 39 3 3 s10_39 s10_42)))) (@segment_append r10 45 23 23 (@segment_append r10 45 11 12 (@segment_append r10 45 5 6 (@segment_append r10 45 2 3 s10_45 s10_47) (@segment_append r10 50 3 3 s10_50 s10_53)) (@segment_append r10 56 6 6 (@segment_append r10 56 3 3 s10_56 s10_59) (@segment_append r10 62 3 3 s10_62 s10_65))) (@segment_append r10 68 11 12 (@segment_append r10 68 5 6 (@segment_append r10 68 2 3 s10_68 s10_70) (@segment_append r10 73 3 3 s10_73 s10_76)) (@segment_append r10 79 6 6 (@segment_append r10 79 3 3 s10_79 s10_82) (@segment_append r10 85 3 3 s10_85 s10_88))))) (@segment_append r10 91 45 46 (@segment_append r10 91 22 23 (@segment_append r10 91 11 11 (@segment_append r10 91 5 6 (@segment_append r10 91 2 3 s10_91 s10_93) (@segment_append r10 96 3 3 s10_96 s10_99)) (@segment_append r10 102 5 6 (@segment_append r10 102 2 3 s10_102 s10_104) (@segment_append r10 107 3 3 s10_107 s10_110))) (@segment_append r10 113 11 12 (@segment_append r10 113 5 6 (@segment_append r10 113 2 3 s10_113 s10_115) (@segment_append r10 118 3 3 s10_118 s10_121)) (@segment_append r10 124 6 6 (@segment_append r10 124 3 3 s10_124 s10_127) (@segment_append r10 130 3 3 s10_130 s10_133)))) (@segment_append r10 136 23 23 (@segment_append r10 136 11 12 (@segment_append r10 136 5 6 (@segment_append r10 136 2 3 s10_136 s10_138) (@segment_append r10 141 3 3 s10_141 s10_144)) (@segment_append r10 147 6 6 (@segment_append r10 147 3 3 s10_147 s10_150) (@segment_append r10 153 3 3 s10_153 s10_156))) (@segment_append r10 159 11 12 (@segment_append r10 159 5 6 (@segment_append r10 159 2 3 s10_159 s10_161) (@segment_append r10 164 3 3 s10_164 s10_167)) (@segment_append r10 170 6 6 (@segment_append r10 170 3 3 s10_170 s10_173) (@segment_append r10 176 3 3 s10_176 s10_179))))))

def r11 := cell poly3 2025 13 14 (some 1) t11
theorem s11_0 : segment r11 0 2 = true := by decide +kernel
theorem s11_2 : segment r11 2 3 = true := by decide +kernel
theorem s11_5 : segment r11 5 3 = true := by decide +kernel
theorem s11_8 : segment r11 8 3 = true := by decide +kernel
theorem s11_11 : segment r11 11 2 = true := by decide +kernel
theorem s11_13 : segment r11 13 3 = true := by decide +kernel
theorem s11_16 : segment r11 16 3 = true := by decide +kernel
theorem s11_19 : segment r11 19 3 = true := by decide +kernel
theorem s11_22 : segment r11 22 2 = true := by decide +kernel
theorem s11_24 : segment r11 24 3 = true := by decide +kernel
theorem s11_27 : segment r11 27 3 = true := by decide +kernel
theorem s11_30 : segment r11 30 3 = true := by decide +kernel
theorem s11_33 : segment r11 33 3 = true := by decide +kernel
theorem s11_36 : segment r11 36 3 = true := by decide +kernel
theorem s11_39 : segment r11 39 3 = true := by decide +kernel
theorem s11_42 : segment r11 42 3 = true := by decide +kernel
theorem s11_45 : segment r11 45 2 = true := by decide +kernel
theorem s11_47 : segment r11 47 3 = true := by decide +kernel
theorem s11_50 : segment r11 50 3 = true := by decide +kernel
theorem s11_53 : segment r11 53 3 = true := by decide +kernel
theorem s11_56 : segment r11 56 3 = true := by decide +kernel
theorem s11_59 : segment r11 59 3 = true := by decide +kernel
theorem s11_62 : segment r11 62 3 = true := by decide +kernel
theorem s11_65 : segment r11 65 3 = true := by decide +kernel
theorem s11_68 : segment r11 68 2 = true := by decide +kernel
theorem s11_70 : segment r11 70 3 = true := by decide +kernel
theorem s11_73 : segment r11 73 3 = true := by decide +kernel
theorem s11_76 : segment r11 76 3 = true := by decide +kernel
theorem s11_79 : segment r11 79 3 = true := by decide +kernel
theorem s11_82 : segment r11 82 3 = true := by decide +kernel
theorem s11_85 : segment r11 85 3 = true := by decide +kernel
theorem s11_88 : segment r11 88 3 = true := by decide +kernel
theorem s11_91 : segment r11 91 2 = true := by decide +kernel
theorem s11_93 : segment r11 93 3 = true := by decide +kernel
theorem s11_96 : segment r11 96 3 = true := by decide +kernel
theorem s11_99 : segment r11 99 3 = true := by decide +kernel
theorem s11_102 : segment r11 102 2 = true := by decide +kernel
theorem s11_104 : segment r11 104 3 = true := by decide +kernel
theorem s11_107 : segment r11 107 3 = true := by decide +kernel
theorem s11_110 : segment r11 110 3 = true := by decide +kernel
theorem s11_113 : segment r11 113 2 = true := by decide +kernel
theorem s11_115 : segment r11 115 3 = true := by decide +kernel
theorem s11_118 : segment r11 118 3 = true := by decide +kernel
theorem s11_121 : segment r11 121 3 = true := by decide +kernel
theorem s11_124 : segment r11 124 3 = true := by decide +kernel
theorem s11_127 : segment r11 127 3 = true := by decide +kernel
theorem s11_130 : segment r11 130 3 = true := by decide +kernel
theorem s11_133 : segment r11 133 3 = true := by decide +kernel
theorem s11_136 : segment r11 136 2 = true := by decide +kernel
theorem s11_138 : segment r11 138 3 = true := by decide +kernel
theorem s11_141 : segment r11 141 3 = true := by decide +kernel
theorem s11_144 : segment r11 144 3 = true := by decide +kernel
theorem s11_147 : segment r11 147 3 = true := by decide +kernel
theorem s11_150 : segment r11 150 3 = true := by decide +kernel
theorem s11_153 : segment r11 153 3 = true := by decide +kernel
theorem s11_156 : segment r11 156 3 = true := by decide +kernel
theorem s11_159 : segment r11 159 2 = true := by decide +kernel
theorem s11_161 : segment r11 161 3 = true := by decide +kernel
theorem s11_164 : segment r11 164 3 = true := by decide +kernel
theorem s11_167 : segment r11 167 3 = true := by decide +kernel
theorem s11_170 : segment r11 170 3 = true := by decide +kernel
theorem s11_173 : segment r11 173 3 = true := by decide +kernel
theorem s11_176 : segment r11 176 3 = true := by decide +kernel
theorem s11_179 : segment r11 179 3 = true := by decide +kernel
theorem checked11 : segment r11 0 182 = true :=
  (@segment_append r11 0 91 91 (@segment_append r11 0 45 46 (@segment_append r11 0 22 23 (@segment_append r11 0 11 11 (@segment_append r11 0 5 6 (@segment_append r11 0 2 3 s11_0 s11_2) (@segment_append r11 5 3 3 s11_5 s11_8)) (@segment_append r11 11 5 6 (@segment_append r11 11 2 3 s11_11 s11_13) (@segment_append r11 16 3 3 s11_16 s11_19))) (@segment_append r11 22 11 12 (@segment_append r11 22 5 6 (@segment_append r11 22 2 3 s11_22 s11_24) (@segment_append r11 27 3 3 s11_27 s11_30)) (@segment_append r11 33 6 6 (@segment_append r11 33 3 3 s11_33 s11_36) (@segment_append r11 39 3 3 s11_39 s11_42)))) (@segment_append r11 45 23 23 (@segment_append r11 45 11 12 (@segment_append r11 45 5 6 (@segment_append r11 45 2 3 s11_45 s11_47) (@segment_append r11 50 3 3 s11_50 s11_53)) (@segment_append r11 56 6 6 (@segment_append r11 56 3 3 s11_56 s11_59) (@segment_append r11 62 3 3 s11_62 s11_65))) (@segment_append r11 68 11 12 (@segment_append r11 68 5 6 (@segment_append r11 68 2 3 s11_68 s11_70) (@segment_append r11 73 3 3 s11_73 s11_76)) (@segment_append r11 79 6 6 (@segment_append r11 79 3 3 s11_79 s11_82) (@segment_append r11 85 3 3 s11_85 s11_88))))) (@segment_append r11 91 45 46 (@segment_append r11 91 22 23 (@segment_append r11 91 11 11 (@segment_append r11 91 5 6 (@segment_append r11 91 2 3 s11_91 s11_93) (@segment_append r11 96 3 3 s11_96 s11_99)) (@segment_append r11 102 5 6 (@segment_append r11 102 2 3 s11_102 s11_104) (@segment_append r11 107 3 3 s11_107 s11_110))) (@segment_append r11 113 11 12 (@segment_append r11 113 5 6 (@segment_append r11 113 2 3 s11_113 s11_115) (@segment_append r11 118 3 3 s11_118 s11_121)) (@segment_append r11 124 6 6 (@segment_append r11 124 3 3 s11_124 s11_127) (@segment_append r11 130 3 3 s11_130 s11_133)))) (@segment_append r11 136 23 23 (@segment_append r11 136 11 12 (@segment_append r11 136 5 6 (@segment_append r11 136 2 3 s11_136 s11_138) (@segment_append r11 141 3 3 s11_141 s11_144)) (@segment_append r11 147 6 6 (@segment_append r11 147 3 3 s11_147 s11_150) (@segment_append r11 153 3 3 s11_153 s11_156))) (@segment_append r11 159 11 12 (@segment_append r11 159 5 6 (@segment_append r11 159 2 3 s11_159 s11_161) (@segment_append r11 164 3 3 s11_164 s11_167)) (@segment_append r11 170 6 6 (@segment_append r11 170 3 3 s11_170 s11_173) (@segment_append r11 176 3 3 s11_176 s11_179))))))

def r12 := cell poly3 2025 13 14 (some 2) t12
theorem s12_0 : segment r12 0 2 = true := by decide +kernel
theorem s12_2 : segment r12 2 3 = true := by decide +kernel
theorem s12_5 : segment r12 5 3 = true := by decide +kernel
theorem s12_8 : segment r12 8 3 = true := by decide +kernel
theorem s12_11 : segment r12 11 2 = true := by decide +kernel
theorem s12_13 : segment r12 13 3 = true := by decide +kernel
theorem s12_16 : segment r12 16 3 = true := by decide +kernel
theorem s12_19 : segment r12 19 3 = true := by decide +kernel
theorem s12_22 : segment r12 22 2 = true := by decide +kernel
theorem s12_24 : segment r12 24 3 = true := by decide +kernel
theorem s12_27 : segment r12 27 3 = true := by decide +kernel
theorem s12_30 : segment r12 30 3 = true := by decide +kernel
theorem s12_33 : segment r12 33 3 = true := by decide +kernel
theorem s12_36 : segment r12 36 3 = true := by decide +kernel
theorem s12_39 : segment r12 39 3 = true := by decide +kernel
theorem s12_42 : segment r12 42 3 = true := by decide +kernel
theorem s12_45 : segment r12 45 2 = true := by decide +kernel
theorem s12_47 : segment r12 47 3 = true := by decide +kernel
theorem s12_50 : segment r12 50 3 = true := by decide +kernel
theorem s12_53 : segment r12 53 3 = true := by decide +kernel
theorem s12_56 : segment r12 56 3 = true := by decide +kernel
theorem s12_59 : segment r12 59 3 = true := by decide +kernel
theorem s12_62 : segment r12 62 3 = true := by decide +kernel
theorem s12_65 : segment r12 65 3 = true := by decide +kernel
theorem s12_68 : segment r12 68 2 = true := by decide +kernel
theorem s12_70 : segment r12 70 3 = true := by decide +kernel
theorem s12_73 : segment r12 73 3 = true := by decide +kernel
theorem s12_76 : segment r12 76 3 = true := by decide +kernel
theorem s12_79 : segment r12 79 3 = true := by decide +kernel
theorem s12_82 : segment r12 82 3 = true := by decide +kernel
theorem s12_85 : segment r12 85 3 = true := by decide +kernel
theorem s12_88 : segment r12 88 3 = true := by decide +kernel
theorem s12_91 : segment r12 91 2 = true := by decide +kernel
theorem s12_93 : segment r12 93 3 = true := by decide +kernel
theorem s12_96 : segment r12 96 3 = true := by decide +kernel
theorem s12_99 : segment r12 99 3 = true := by decide +kernel
theorem s12_102 : segment r12 102 2 = true := by decide +kernel
theorem s12_104 : segment r12 104 3 = true := by decide +kernel
theorem s12_107 : segment r12 107 3 = true := by decide +kernel
theorem s12_110 : segment r12 110 3 = true := by decide +kernel
theorem s12_113 : segment r12 113 2 = true := by decide +kernel
theorem s12_115 : segment r12 115 3 = true := by decide +kernel
theorem s12_118 : segment r12 118 3 = true := by decide +kernel
theorem s12_121 : segment r12 121 3 = true := by decide +kernel
theorem s12_124 : segment r12 124 3 = true := by decide +kernel
theorem s12_127 : segment r12 127 3 = true := by decide +kernel
theorem s12_130 : segment r12 130 3 = true := by decide +kernel
theorem s12_133 : segment r12 133 3 = true := by decide +kernel
theorem s12_136 : segment r12 136 2 = true := by decide +kernel
theorem s12_138 : segment r12 138 3 = true := by decide +kernel
theorem s12_141 : segment r12 141 3 = true := by decide +kernel
theorem s12_144 : segment r12 144 3 = true := by decide +kernel
theorem s12_147 : segment r12 147 3 = true := by decide +kernel
theorem s12_150 : segment r12 150 3 = true := by decide +kernel
theorem s12_153 : segment r12 153 3 = true := by decide +kernel
theorem s12_156 : segment r12 156 3 = true := by decide +kernel
theorem s12_159 : segment r12 159 2 = true := by decide +kernel
theorem s12_161 : segment r12 161 3 = true := by decide +kernel
theorem s12_164 : segment r12 164 3 = true := by decide +kernel
theorem s12_167 : segment r12 167 3 = true := by decide +kernel
theorem s12_170 : segment r12 170 3 = true := by decide +kernel
theorem s12_173 : segment r12 173 3 = true := by decide +kernel
theorem s12_176 : segment r12 176 3 = true := by decide +kernel
theorem s12_179 : segment r12 179 3 = true := by decide +kernel
theorem checked12 : segment r12 0 182 = true :=
  (@segment_append r12 0 91 91 (@segment_append r12 0 45 46 (@segment_append r12 0 22 23 (@segment_append r12 0 11 11 (@segment_append r12 0 5 6 (@segment_append r12 0 2 3 s12_0 s12_2) (@segment_append r12 5 3 3 s12_5 s12_8)) (@segment_append r12 11 5 6 (@segment_append r12 11 2 3 s12_11 s12_13) (@segment_append r12 16 3 3 s12_16 s12_19))) (@segment_append r12 22 11 12 (@segment_append r12 22 5 6 (@segment_append r12 22 2 3 s12_22 s12_24) (@segment_append r12 27 3 3 s12_27 s12_30)) (@segment_append r12 33 6 6 (@segment_append r12 33 3 3 s12_33 s12_36) (@segment_append r12 39 3 3 s12_39 s12_42)))) (@segment_append r12 45 23 23 (@segment_append r12 45 11 12 (@segment_append r12 45 5 6 (@segment_append r12 45 2 3 s12_45 s12_47) (@segment_append r12 50 3 3 s12_50 s12_53)) (@segment_append r12 56 6 6 (@segment_append r12 56 3 3 s12_56 s12_59) (@segment_append r12 62 3 3 s12_62 s12_65))) (@segment_append r12 68 11 12 (@segment_append r12 68 5 6 (@segment_append r12 68 2 3 s12_68 s12_70) (@segment_append r12 73 3 3 s12_73 s12_76)) (@segment_append r12 79 6 6 (@segment_append r12 79 3 3 s12_79 s12_82) (@segment_append r12 85 3 3 s12_85 s12_88))))) (@segment_append r12 91 45 46 (@segment_append r12 91 22 23 (@segment_append r12 91 11 11 (@segment_append r12 91 5 6 (@segment_append r12 91 2 3 s12_91 s12_93) (@segment_append r12 96 3 3 s12_96 s12_99)) (@segment_append r12 102 5 6 (@segment_append r12 102 2 3 s12_102 s12_104) (@segment_append r12 107 3 3 s12_107 s12_110))) (@segment_append r12 113 11 12 (@segment_append r12 113 5 6 (@segment_append r12 113 2 3 s12_113 s12_115) (@segment_append r12 118 3 3 s12_118 s12_121)) (@segment_append r12 124 6 6 (@segment_append r12 124 3 3 s12_124 s12_127) (@segment_append r12 130 3 3 s12_130 s12_133)))) (@segment_append r12 136 23 23 (@segment_append r12 136 11 12 (@segment_append r12 136 5 6 (@segment_append r12 136 2 3 s12_136 s12_138) (@segment_append r12 141 3 3 s12_141 s12_144)) (@segment_append r12 147 6 6 (@segment_append r12 147 3 3 s12_147 s12_150) (@segment_append r12 153 3 3 s12_153 s12_156))) (@segment_append r12 159 11 12 (@segment_append r12 159 5 6 (@segment_append r12 159 2 3 s12_159 s12_161) (@segment_append r12 164 3 3 s12_164 s12_167)) (@segment_append r12 170 6 6 (@segment_append r12 170 3 3 s12_170 s12_173) (@segment_append r12 176 3 3 s12_176 s12_179))))))

def r13 := cell poly3 2025 13 14 (some 3) t13
theorem s13_0 : segment r13 0 2 = true := by decide +kernel
theorem s13_2 : segment r13 2 3 = true := by decide +kernel
theorem s13_5 : segment r13 5 3 = true := by decide +kernel
theorem s13_8 : segment r13 8 3 = true := by decide +kernel
theorem s13_11 : segment r13 11 2 = true := by decide +kernel
theorem s13_13 : segment r13 13 3 = true := by decide +kernel
theorem s13_16 : segment r13 16 3 = true := by decide +kernel
theorem s13_19 : segment r13 19 3 = true := by decide +kernel
theorem s13_22 : segment r13 22 2 = true := by decide +kernel
theorem s13_24 : segment r13 24 3 = true := by decide +kernel
theorem s13_27 : segment r13 27 3 = true := by decide +kernel
theorem s13_30 : segment r13 30 3 = true := by decide +kernel
theorem s13_33 : segment r13 33 3 = true := by decide +kernel
theorem s13_36 : segment r13 36 3 = true := by decide +kernel
theorem s13_39 : segment r13 39 3 = true := by decide +kernel
theorem s13_42 : segment r13 42 3 = true := by decide +kernel
theorem s13_45 : segment r13 45 2 = true := by decide +kernel
theorem s13_47 : segment r13 47 3 = true := by decide +kernel
theorem s13_50 : segment r13 50 3 = true := by decide +kernel
theorem s13_53 : segment r13 53 3 = true := by decide +kernel
theorem s13_56 : segment r13 56 3 = true := by decide +kernel
theorem s13_59 : segment r13 59 3 = true := by decide +kernel
theorem s13_62 : segment r13 62 3 = true := by decide +kernel
theorem s13_65 : segment r13 65 3 = true := by decide +kernel
theorem s13_68 : segment r13 68 2 = true := by decide +kernel
theorem s13_70 : segment r13 70 3 = true := by decide +kernel
theorem s13_73 : segment r13 73 3 = true := by decide +kernel
theorem s13_76 : segment r13 76 3 = true := by decide +kernel
theorem s13_79 : segment r13 79 3 = true := by decide +kernel
theorem s13_82 : segment r13 82 3 = true := by decide +kernel
theorem s13_85 : segment r13 85 3 = true := by decide +kernel
theorem s13_88 : segment r13 88 3 = true := by decide +kernel
theorem s13_91 : segment r13 91 2 = true := by decide +kernel
theorem s13_93 : segment r13 93 3 = true := by decide +kernel
theorem s13_96 : segment r13 96 3 = true := by decide +kernel
theorem s13_99 : segment r13 99 3 = true := by decide +kernel
theorem s13_102 : segment r13 102 2 = true := by decide +kernel
theorem s13_104 : segment r13 104 3 = true := by decide +kernel
theorem s13_107 : segment r13 107 3 = true := by decide +kernel
theorem s13_110 : segment r13 110 3 = true := by decide +kernel
theorem s13_113 : segment r13 113 2 = true := by decide +kernel
theorem s13_115 : segment r13 115 3 = true := by decide +kernel
theorem s13_118 : segment r13 118 3 = true := by decide +kernel
theorem s13_121 : segment r13 121 3 = true := by decide +kernel
theorem s13_124 : segment r13 124 3 = true := by decide +kernel
theorem s13_127 : segment r13 127 3 = true := by decide +kernel
theorem s13_130 : segment r13 130 3 = true := by decide +kernel
theorem s13_133 : segment r13 133 3 = true := by decide +kernel
theorem s13_136 : segment r13 136 2 = true := by decide +kernel
theorem s13_138 : segment r13 138 3 = true := by decide +kernel
theorem s13_141 : segment r13 141 3 = true := by decide +kernel
theorem s13_144 : segment r13 144 3 = true := by decide +kernel
theorem s13_147 : segment r13 147 3 = true := by decide +kernel
theorem s13_150 : segment r13 150 3 = true := by decide +kernel
theorem s13_153 : segment r13 153 3 = true := by decide +kernel
theorem s13_156 : segment r13 156 3 = true := by decide +kernel
theorem s13_159 : segment r13 159 2 = true := by decide +kernel
theorem s13_161 : segment r13 161 3 = true := by decide +kernel
theorem s13_164 : segment r13 164 3 = true := by decide +kernel
theorem s13_167 : segment r13 167 3 = true := by decide +kernel
theorem s13_170 : segment r13 170 3 = true := by decide +kernel
theorem s13_173 : segment r13 173 3 = true := by decide +kernel
theorem s13_176 : segment r13 176 3 = true := by decide +kernel
theorem s13_179 : segment r13 179 3 = true := by decide +kernel
theorem checked13 : segment r13 0 182 = true :=
  (@segment_append r13 0 91 91 (@segment_append r13 0 45 46 (@segment_append r13 0 22 23 (@segment_append r13 0 11 11 (@segment_append r13 0 5 6 (@segment_append r13 0 2 3 s13_0 s13_2) (@segment_append r13 5 3 3 s13_5 s13_8)) (@segment_append r13 11 5 6 (@segment_append r13 11 2 3 s13_11 s13_13) (@segment_append r13 16 3 3 s13_16 s13_19))) (@segment_append r13 22 11 12 (@segment_append r13 22 5 6 (@segment_append r13 22 2 3 s13_22 s13_24) (@segment_append r13 27 3 3 s13_27 s13_30)) (@segment_append r13 33 6 6 (@segment_append r13 33 3 3 s13_33 s13_36) (@segment_append r13 39 3 3 s13_39 s13_42)))) (@segment_append r13 45 23 23 (@segment_append r13 45 11 12 (@segment_append r13 45 5 6 (@segment_append r13 45 2 3 s13_45 s13_47) (@segment_append r13 50 3 3 s13_50 s13_53)) (@segment_append r13 56 6 6 (@segment_append r13 56 3 3 s13_56 s13_59) (@segment_append r13 62 3 3 s13_62 s13_65))) (@segment_append r13 68 11 12 (@segment_append r13 68 5 6 (@segment_append r13 68 2 3 s13_68 s13_70) (@segment_append r13 73 3 3 s13_73 s13_76)) (@segment_append r13 79 6 6 (@segment_append r13 79 3 3 s13_79 s13_82) (@segment_append r13 85 3 3 s13_85 s13_88))))) (@segment_append r13 91 45 46 (@segment_append r13 91 22 23 (@segment_append r13 91 11 11 (@segment_append r13 91 5 6 (@segment_append r13 91 2 3 s13_91 s13_93) (@segment_append r13 96 3 3 s13_96 s13_99)) (@segment_append r13 102 5 6 (@segment_append r13 102 2 3 s13_102 s13_104) (@segment_append r13 107 3 3 s13_107 s13_110))) (@segment_append r13 113 11 12 (@segment_append r13 113 5 6 (@segment_append r13 113 2 3 s13_113 s13_115) (@segment_append r13 118 3 3 s13_118 s13_121)) (@segment_append r13 124 6 6 (@segment_append r13 124 3 3 s13_124 s13_127) (@segment_append r13 130 3 3 s13_130 s13_133)))) (@segment_append r13 136 23 23 (@segment_append r13 136 11 12 (@segment_append r13 136 5 6 (@segment_append r13 136 2 3 s13_136 s13_138) (@segment_append r13 141 3 3 s13_141 s13_144)) (@segment_append r13 147 6 6 (@segment_append r13 147 3 3 s13_147 s13_150) (@segment_append r13 153 3 3 s13_153 s13_156))) (@segment_append r13 159 11 12 (@segment_append r13 159 5 6 (@segment_append r13 159 2 3 s13_159 s13_161) (@segment_append r13 164 3 3 s13_164 s13_167)) (@segment_append r13 170 6 6 (@segment_append r13 170 3 3 s13_170 s13_173) (@segment_append r13 176 3 3 s13_176 s13_179))))))

-- End interval rows

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed

/-! RetainedGuardCounts2752. Signed expansion and integer terminal bounds. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.UnionLaw.Certified
open Finset Contacts PhysicalRanks FastPairs
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option Elab.async false

theorem quiet (t : Column) (m : Contacts.Masks.Mask) (d : Site) :
    (∑ y : Column, Masks.silent (realize d y) (realize 0 t) m) = (centerAt t m d : ℚ) := by
  simp only [Masks.silentEq,Masks.ind]
  exact_mod_cast fourCount t m d

theorem shifts_eq (f : Site → ℚ) :
    (∑ o : ↥Witness.offsets, f (siteOf o)) = ∑ d ∈ shifts, f d := by
  have aux := sum_attach Witness.offsets (fun z : ℤ => f ⟨z.toNat % 2049,Nat.mod_lt _ (by decide)⟩)
  refine aux.trans ?_
  unfold Witness.offsets shifts
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  change f 512 + (f 513 + (f 1024 + (f 1025 + (f 1536 + f 1537)))) =
    f 512 + (f 1537 + (f 513 + (f 1536 + (f 1024 + f 1025))))
  ac_rfl

theorem distant (t : Column) (m : Contacts.Masks.Mask) :
    (∑ y : Outside, Masks.silent (realize (siteOf y.1) y.2) (realize 0 t) m) =
    (offAt t m : ℚ) := by
  rw [Fintype.sum_prod_type]
  simp_rw [quiet]
  rw [shifts_eq (fun d => (centerAt t m d : ℚ)),offAt,sumSides,Nat.cast_sum]
  rfl

theorem choices {X : Type} [Fintype X] (n : ℕ) (f : X → ℚ) :
    (∑ x, f x)^n = ∑ v : Fin n → X, ∏ i, f (v i) := by
  simpa using Fintype.prod_sum (fun (_ : Fin n) (x : X) => f x)

theorem count_eq (c h : ℕ) : (guardCounts c h : ℤ) =
    FastPairs.evaluate (FastPairs.mono c h) 165 := by
  suffices (guardCounts c h : ℚ) =
      (FastPairs.evaluate (FastPairs.mono c h) 165 : ℚ) by exact_mod_cast this
  rw [columns 0,signedCount]
  push_cast
  refine sum_congr rfl fun t _ => ?_
  have ex (u : Fin c → Column) (v : Fin h → Outside) :=
    Masks.signedExpansion (drawn 0 u v) (realize 0 t)
  unfold Masks.ind at ex
  simp_rw [ex]
  simp only [Fintype.prod_sum_type,drawn,Sum.elim_inl,Sum.elim_inr,zero_add]
  simp_rw [sum_comm (s := (univ : Finset (Fin h → Outside)))
    (t := (univ : Finset Contacts.Masks.Mask))]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  unfold FastPairs.mono
  push_cast
  rw [← quiet,← distant,choices,choices]
  simp only [sum_mul,mul_sum]
  rw [sum_comm]

theorem group0 : ∀ h : Fin 5,
    FastPairs.evaluate (FastPairs.mono 0 h.val) 165 = (cached 0 h.val : ℤ) := by
  decide +kernel

theorem group1 : ∀ h : Fin 5,
    FastPairs.evaluate (FastPairs.mono 1 h.val) 165 = (cached 1 h.val : ℤ) := by
  decide +kernel

theorem group2 : ∀ h : Fin 5,
    FastPairs.evaluate (FastPairs.mono 2 h.val) 165 = (cached 2 h.val : ℤ) := by
  decide +kernel

theorem group3 : ∀ h : Fin 5,
    FastPairs.evaluate (FastPairs.mono 3 h.val) 165 = (cached 3 h.val : ℤ) := by
  decide +kernel

theorem group4 : ∀ h : Fin 5,
    FastPairs.evaluate (FastPairs.mono 4 h.val) 165 = (cached 4 h.val : ℤ) := by
  decide +kernel

theorem group5 : ∀ h : Fin 5,
    FastPairs.evaluate (FastPairs.mono 5 h.val) 165 = (cached 5 h.val : ℤ) := by
  decide +kernel

theorem group6 : ∀ h : Fin 5,
    FastPairs.evaluate (FastPairs.mono 6 h.val) 165 = (cached 6 h.val : ℤ) := by
  decide +kernel

theorem group7 : ∀ h : Fin 5,
    FastPairs.evaluate (FastPairs.mono 7 h.val) 165 = (cached 7 h.val : ℤ) := by
  decide +kernel

theorem group8 : ∀ h : Fin 5,
    FastPairs.evaluate (FastPairs.mono 8 h.val) 165 = (cached 8 h.val : ℤ) := by
  decide +kernel

theorem group9 : ∀ h : Fin 5,
    FastPairs.evaluate (FastPairs.mono 9 h.val) 165 = (cached 9 h.val : ℤ) := by
  decide +kernel

theorem group10 : ∀ h : Fin 5,
    FastPairs.evaluate (FastPairs.mono 10 h.val) 165 = (cached 10 h.val : ℤ) := by
  decide +kernel

theorem group11 : ∀ h : Fin 5,
    FastPairs.evaluate (FastPairs.mono 11 h.val) 165 = (cached 11 h.val : ℤ) := by
  decide +kernel

theorem group12 : ∀ h : Fin 5,
    FastPairs.evaluate (FastPairs.mono 12 h.val) 165 = (cached 12 h.val : ℤ) := by
  decide +kernel

theorem cached_eq (c h : ℕ) (hc : c < 13) (hh : h < 5) :
    guardCounts c h = cached c h := by
  have e : FastPairs.evaluate (FastPairs.mono c h) 165 = (cached c h : ℤ) := by
    interval_cases c
    · exact group0 ⟨h,hh⟩
    · exact group1 ⟨h,hh⟩
    · exact group2 ⟨h,hh⟩
    · exact group3 ⟨h,hh⟩
    · exact group4 ⟨h,hh⟩
    · exact group5 ⟨h,hh⟩
    · exact group6 ⟨h,hh⟩
    · exact group7 ⟨h,hh⟩
    · exact group8 ⟨h,hh⟩
    · exact group9 ⟨h,hh⟩
    · exact group10 ⟨h,hh⟩
    · exact group11 ⟨h,hh⟩
    · exact group12 ⟨h,hh⟩
  rw [← count_eq] at e
  exact_mod_cast e

theorem den_pos (c : ℕ) : 0 < den c := by unfold den; positivity

theorem term_eq (c r : ℕ) (hc : c < 13) (h : Fin 5) :
    guardTerm guardCounts c r h.val * den c = (term c r h.val : ℚ) := by
  unfold guardTerm term den
  rw [cached_eq c _ hc h.isLt]
  fin_cases h <;> norm_num [Nat.factorial,pow_add,pow_succ] <;>
    field_simp <;> ring

theorem numerator_eq (c r : ℕ) (hc : c < 13) :
    guardPrice guardCounts c r * den c = (numerator c r : ℚ) := by
  have pos : (0 : ℚ) ≤ den c := by positivity
  rw [guardPrice,min_mul_of_nonneg _ _ pos,one_mul,sum_mul]
  simp_rw [term_eq c r hc]
  simp [numerator,Fin.sum_univ_succ]

theorem terminal_left (c r : ℕ) (hc : c < 13) :
    (terminal 0 c r : ℚ) / 2^200 ≤ guardPrice guardCounts c r := by
  have hd : (0 : ℚ) < den c := by exact_mod_cast den_pos c
  rw [div_le_iff₀ (by positivity),← mul_le_mul_iff_left₀ hd,mul_right_comm (guardPrice guardCounts c r),numerator_eq c r hc]
  unfold terminal
  simp only [zero_mul,add_zero]
  exact_mod_cast Nat.div_mul_le_self (numerator c r * 2^200) (den c)

theorem terminal_right (c r : ℕ) (hc : c < 13) :
    guardPrice guardCounts c r ≤ (terminal 1 c r : ℚ) / 2^200 := by
  have hd : (0 : ℚ) < den c := by exact_mod_cast den_pos c
  rw [le_div_iff₀ (by positivity),← mul_le_mul_iff_left₀ hd,mul_right_comm (guardPrice guardCounts c r),numerator_eq c r hc]
  suffices numerator c r * 2^200 ≤ terminal 1 c r * den c by exact_mod_cast this
  have hd' := den_pos c
  unfold terminal
  have bound (x : ℕ) : x ≤ (x + 1 * (den c - 1)) / den c * den c := by
    have e := Nat.mod_add_div (x + 1 * (den c - 1)) (den c)
    have l := Nat.mod_lt (x + 1 * (den c - 1)) hd'
    rw [mul_comm (den c)] at e
    omega
  exact bound _

theorem terminal_cap (u c r : ℕ) (hu : u ≤ 1) : terminal u c r ≤ 2^200 := by
  have hd := den_pos c
  have hn := Nat.mul_le_mul_right (2^200) (show numerator c r ≤ den c from min_le_left _ _)
  have h := Nat.mul_le_mul_right (den c - 1) hu
  rw [terminal,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hd, Nat.succ_mul,mul_comm (2^200)]
  omega

def tariff (p : ℕ → Fin 4 → ℕ) (cost : ℕ → ℕ) (g : Bool → ℕ) (front : Fin 7 → ℕ) :
    Tariff where
  arrive i s := 32 * p (s / 4) i
  price := cost
  guard := g
  front := front

theorem block_eq (p : ℕ → Fin 4 → ℕ) (cost : ℕ → ℕ) (g : Bool → ℕ) (front : Fin 7 → ℕ)
    (z : Fin 11) (f : Fin 8) :
    (tariff p cost g front).blockPrice z f = p z.val (Tariff.group f) := by
  have e (a : Fin 4) : Front.slot z a / 4 = z.val := by unfold Front.slot; omega
  unfold Tariff.blockPrice
  simp only [tariff,e]
  have s (n : ℕ) : (univ : Finset (Fin 4)).sup (fun _ => n) = n :=
    le_antisymm (Finset.sup_le fun _ _ => le_rfl)
      (le_sup (s := univ) (f := fun _ : Fin 4 => n) (mem_univ 0))
  rw [s]
  omega

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.UnionLaw.Certified

/-! RetainedBackward2752. Decode shared exponents and take the central
coefficient of each weighted mask convolution. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1400
set_option maxRecDepth 24000

def reverseSeries (n B : ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ range n, f i * B^(n-1-i)

def cross (n : ℕ) (f g : ℕ → ℕ) (k : ℕ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, if i+(n-1-j) = k then f i * g j else 0

theorem cross_at (n : ℕ) (f g : ℕ → ℕ) :
    cross n f g (n-1) = ∑ i ∈ range n, f i * g i := by
  refine sum_congr rfl fun i hi => ?_
  have lt := mem_range.mp hi
  rw [sum_eq_single_of_mem i hi]
  · rw [if_pos (by omega)]
  · intro j hj ne
    have := mem_range.mp hj
    exact if_neg (by omega)

theorem cross_bound (n : ℕ) (f g : ℕ → ℕ) (k : ℕ) :
    cross n f g k ≤ (∑ i ∈ range n, f i) * ∑ j ∈ range n, g j := by
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ => by split <;> simp

theorem cross_mul (n B : ℕ) (f g : ℕ → ℕ) :
    series n B f * reverseSeries n B g = series (2*n) B (cross n f g) := by
  simp only [series,reverseSeries,cross,sum_mul,mul_sum,ite_mul,zero_mul]
  conv_lhs => rw [sum_comm]
  rw [sum_comm (s := range (2*n))]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s := range (2*n))]
  refine sum_congr rfl fun j hj => ?_
  have hm : i+(n-1-j) ∈ range (2*n) := by
    simp only [mem_range] at hi hj ⊢
    omega
  rw [sum_ite_eq,if_pos hm,pow_add]
  ring

theorem dot_sum {ι : Type} (I : Finset ι) (n B : ℕ) (f g : ι → ℕ → ℕ)
    (hn : 0 < n)
    (safe : (∑ t ∈ I, (∑ i ∈ range n, f t i) * ∑ j ∈ range n, g t j) < B) :
    (∑ t ∈ I, series n B (f t) * reverseSeries n B (g t)) / B^(n-1) % B =
      ∑ t ∈ I, ∑ i ∈ range n, f t i * g t i := by
  let p := fun k => ∑ t ∈ I, cross n (f t) (g t) k
  have small (k : ℕ) (_hk : k < 2*n) : p k < B :=
    lt_of_le_of_lt (sum_le_sum fun t _ => cross_bound n (f t) (g t) k) safe
  have e : (∑ t ∈ I, series n B (f t) * reverseSeries n B (g t)) =
      series (2*n) B p := by
    simp_rw [cross_mul]
    simp only [series,p,sum_mul]
    exact sum_comm
  rw [e,extract_series _ _ _ small _ (by omega)]
  exact sum_congr rfl fun t _ => cross_at n (f t) (g t)

theorem doubled : 2 * (∑ m ∈ range 15, 120^m * cap m) < 2^322 := by decide +kernel

open SweepMatrix

def band (M c h d k : ℕ) : Finset ℕ :=
  Ico (h-(c+d)) (min M (k+h+1-(c+d)))

def freeCount (S : Miss) (f : Option (Fin 4)) :=
  if S = ∅ then 1 else 15 - must f

theorem band_iff (z : Fin 11) (S : Miss) (f : Option (Fin 4)) (e : ℕ)
    (i h : FirstState) (m : ℕ) (old : 9 ≤ z.val → i.1.val ≤ 18)
    (ok : ∀ a, f = some a → a ∈ S) :
    m ∈ band (freeCount S f) i.1.val h.1.val (must f) (exitLimit z e) ↔
      m+must f < 15 ∧ h.1.val ≤ i.1.val + (m+must f) ∧
      (S = ∅ → m+must f = 0) ∧ (z.val < 9 → i.1.val + (m+must f) - h.1.val ≤ e) := by
  have hf : S = ∅ → must f = 0 := by
    intro he
    cases f with
    | none => rfl
    | some a => exact False.elim (by have := ok a rfl; simp [he] at this)
  rw [band,mem_Ico,lt_min_iff,Nat.lt_sub_iff_add_lt]
  unfold freeCount exitLimit
  have lm : must f ≤ 1 := by cases f <;> simp [must]
  by_cases hs : S = ∅
  · have h0 := hf hs
    simp only [hs,h0,if_true,true_implies]
    split <;> omega
  · simp only [hs,if_false,false_implies,true_and]
    split <;> omega

theorem amounts_band (z : Fin 11) (S : Miss) (f : Option (Fin 4))
    (price : Fin 8 → ℕ) (e : ℕ) (i h : FirstState)
    (old : 9 ≤ z.val → i.1.val ≤ 18) (ok : ∀ a, f = some a → a ∈ S) :
    amounts (table z S price) f i h (univ.filter (localCap 1 e z i h)) =
      band (freeCount S f) i.1.val h.1.val (must f) (exitLimit z e) := by
  ext m
  rw [band_iff z S f e i h m old ok]
  have hs : (table z S price).support = S := rfl
  have e1 : (1 : Fin 3).val ≠ 0 := by decide
  simp only [amounts,mem_image,mem_filter,mem_univ,true_and,Law.feasible,hs,localCap,
    e1,false_and,if_false,Nat.sub_zero]
  constructor
  · rintro ⟨u,⟨exit,a,b,_,s⟩,rfl⟩
    rw [Nat.sub_add_cancel a]
    exact ⟨u.isLt,b,s,exit⟩
  · rintro ⟨a,b,s,exit⟩
    exact ⟨⟨_,a⟩,⟨exit,Nat.le_add_left _ _,b,ok,s⟩,Nat.add_sub_cancel ..⟩

theorem doubled_lane (c p : ℕ) (A : Finset ℕ) (hp : p ≤ 120) (ha : A ⊆ range 15) :
    2 * (∑ m ∈ A, (p-c).descFactorial m * cap m) < 2^322 := by
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ?_) doubled
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => Nat.zero_le _))
  refine sum_le_sum fun m _ => Nat.mul_le_mul ?_ le_rfl
  exact (Nat.descFactorial_le_pow ..).trans
    (Nat.pow_le_pow_left ((Nat.sub_le p c).trans hp) m)
open Uniform2752InteriorBandSieveImagesFast

theorem rep_eq (w : ℕ) (hw : 0 < w) :
    rep w = series 16 (2^w) (fun _ => 1) := by
  have e (n : ℕ) : (2^w)^n = 1 + series n (2^w) (fun _ => 1) * (2^w-1) := by
    induction n with
    | zero => simp [series]
    | succ n ih =>
      have hw' : 0 < (2:ℕ)^w := by positivity
      have h : series (n+1) (2^w) (fun _ => 1) =
          series n (2^w) (fun _ => 1) + (2^w)^n := by simp [series,sum_range_succ]
      rw [h,add_mul,pow_succ,← Nat.add_assoc,← ih,Nat.mul_sub, mul_one]
      have := Nat.mul_le_mul_left ((2^w)^n) hw'
      omega
  have hp : 1 < (2:ℕ)^w := Nat.one_lt_pow hw.ne' (by decide)
  simp only [rep,Nat.shiftLeft_eq,one_mul,mul_comm 16 w,pow_mul,e 16,Nat.add_sub_cancel_left]
  exact Nat.mul_div_cancel _ (by omega)

theorem land_series (W n : ℕ) (g h : ℕ → ℕ) (hg : ∀ i < n, g i < 2^W)
    (hh : ∀ i < n, h i < 2^W) :
    series n (2^W) g &&& series n (2^W) h = series n (2^W) (fun i => g i &&& h i) := by
  induction n generalizing g h with
  | zero => simp [series]
  | succ n ih =>
    rw [peel,peel,peel,land_split W _ _ _ _ (hg 0 (by omega)) (hh 0 (by omega))]
    rw [ih _ _ (fun i hi => hg (i+1) (by omega)) (fun i hi => hh (i+1) (by omega))]

theorem land_strip (x k w : ℕ) :
    x &&& ((2^w-1)*2^k) = x / 2^k % 2^w * 2^k := by
  have eq := land_split k _ (x/2^k) 0 (2^w-1) (Nat.mod_lt x (show 0 < 2^k by positivity))
    (by positivity)
  rw [Nat.mod_add_div,zero_add,Nat.and_zero,zero_add,Nat.and_two_pow_sub_one_eq_mod] at eq
  rw [mul_comm (2^w-1),eq,mul_comm]

theorem reshape (W r : ℕ) (f : ℕ → ℕ) :
    series 16 (2^(W+r)) f =
      series 16 (2^W) (fun i => f i * 2^(r*i)) := by
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [pow_add,mul_pow,pow_mul]
  ring

theorem scatter_eq (x r : ℕ) (hr : 17*r ≤ 1280) (hx : x < 2^(16*r)) :
    scatter x r = series 16 (2^1280) (fun i => x / 2^(r*i) % 2^r) := by
  let W := 1280-r
  have hw : 16*r ≤ W := by unfold W; omega
  have e : 1280 = W+r := by unfold W; omega
  have l : x * rep (1280-r) = series 16 (2^W) (fun _ => x) := by
    rw [rep_eq _ (by omega)]
    simp only [W,series,mul_sum,one_mul]
  have mask : rep 1280 * ((1 <<< r)-1) =
      series 16 (2^1280) (fun _ => 2^r-1) := by
    rw [rep_eq _ (by decide),Nat.shiftLeft_eq,one_mul]
    simp only [series,mul_sum,one_mul,mul_comm _ (2^r-1)]
  rw [scatter,l,mask,e,reshape W r,reshape W r]
  have hg (i : ℕ) (hi' : i < 16) : (2^r-1)*2^(r*i) < (2:ℕ)^W := by
    have h : r+r*i ≤ W := by
      have := Nat.mul_le_mul_left r (show i+1 ≤ 16 by omega)
      rw [mul_add,mul_one,mul_comm r 16] at this
      omega
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h)
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) (by decide)) (by positivity)
  rw [land_series W _ _ _ (fun _ _ => hx.trans_le (Nat.pow_le_pow_right (by decide) hw)) hg]
  simp only [land_strip]

theorem splitDecode_eq (up : Bool) (x w e : ℕ) (hw : w ≤ 70)
    (hx : x < 2^(16*(w+1))) :
    splitDecode up x w e = series 16 (2^1280)
      (fun i => sharedValue up w e (x / 2^((w+1)*i) % 2^(w+1))) := by
  let y := fun i => x / 2^((w+1)*i) % 2^(w+1)
  let d := series 16 (2^1280) y
  let m := series 16 (2^1280) (fun i => y i / 2^w)
  let l := series 16 (2^1280) (fun i => y i % 2^w)
  have pow : (2:ℕ)^w < 2^1280 := Nat.pow_lt_pow_right (by decide) (by omega)
  have small (i : ℕ) : y i < 2^(w+1) := Nat.mod_lt _ (by positivity)
  have flag (i : ℕ) : y i &&& 2^w = y i / 2^w * 2^w := by
    have bound : y i / 2^w < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm,← pow_succ]
      exact small i
    simpa only [show (2:ℕ)-1 = 1 by decide,one_mul,pow_one,Nat.mod_eq_of_lt bound]
      using land_strip (y i) w 1
  have marked : d &&& (rep 1280 <<< w) = m * 2^w := by
    have r : rep 1280 <<< w = series 16 (2^1280) (fun _ => 2^w) := by
      rw [Nat.shiftLeft_eq,rep_eq _ (by decide)]
      simp only [series,mul_sum,one_mul,mul_comm _ (2^w)]
    unfold d m
    rw [r,land_series _ _ _ _ (fun i _ =>
      (small i).trans_le (Nat.pow_le_pow_right (by decide) (by omega))) (fun _ _ => pow)]
    simp only [series,sum_mul,flag,mul_right_comm _ (2^w)]
  have decomp : d = l + m * 2^w := by
    unfold d l m series
    rw [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    conv_lhs => lhs; rw [← Nat.mod_add_div (y i) (2^w)]
    ring
  change splitDecode up x w e =
    series 16 (2^1280) (fun i => sharedValue up w e (y i))
  unfold splitDecode
  rw [scatter_eq _ _ (by omega) hx]
  change ((d - (d &&& (rep 1280 <<< w))) <<< e) +
    up.toNat * ((d &&& (rep 1280 <<< w)) >>> w) * ((1 <<< e)-1) = _
  rw [marked,decomp,Nat.add_sub_cancel,Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel _ (by positivity),Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul]
  simp only [l,m,series,sharedValue,add_mul,sum_add_distrib,mul_sum,sum_mul]
  apply congrArg₂ Nat.add
  · refine sum_congr rfl fun _ _ => ?_
    ring
  · refine sum_congr rfl fun _ _ => ?_
    ring

def field (T : ℕ → ℕ) (M : ℕ) (up : Bool) (c h m i : ℕ) :=
  let w := width c m
  let x := getCode w (T (c*M+m)) h i
  sharedValue up w x.1 x.2

theorem inflate_eq (T : ℕ → ℕ) (M : ℕ) (up : Bool) (c h m : ℕ) :
    inflate T M up c h m = series 16 (2^1280) (field T M up c h m) := by
  have hw : width c m ≤ 70 := by unfold width; omega
  exact splitDecode_eq up _ _ _ hw (by
    rw [payload,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by positivity))

theorem fall_eq (p m : ℕ) : fall p m = p.descFactorial m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [fall,ih,Nat.descFactorial_succ]

theorem terms_eq (T : ℕ → ℕ) (M : ℕ) (up : Bool) (p c h low n : ℕ) :
    terms T M up p c h low n =
      ∑ m ∈ Ico low n, (p-c).descFactorial m * inflate T M up c h m := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms]
    split
    · next ht => rw [Ico_eq_empty_of_le ht,sum_empty]
    · next ht => rw [ih,fall_eq,sum_Ico_succ_top (le_of_not_gt ht),add_comm]

def directedLane (T : ℕ → ℕ) (M d : ℕ) (up : Bool) (k p c h i : ℕ) :=
  ∑ m ∈ band M c h d k, (p-c).descFactorial m * field T M up c h m i

theorem layer_eq (T : ℕ → ℕ) (M d : ℕ) (up : Bool) (k p c h : ℕ) :
    layer T M d up k p c h = series 16 (2^1280) (directedLane T M d up k p c h) := by
  have e : layer T M d up k p c h =
      ∑ m ∈ band M c h d k, (p-c).descFactorial m * inflate T M up c h m := by
    rw [layer,band]
    split
    · rw [terms_eq]
      apply sum_subset
      · intro m hm
        simp only [mem_Ico] at hm ⊢
        omega
      · intro m hm hn
        simp only [mem_Ico] at hm hn
        rw [Nat.descFactorial_of_lt (show p-c < m by omega),zero_mul]
    · rw [Ico_eq_empty_of_le (by omega),sum_empty]
  rw [e]
  simp only [inflate_eq,series,directedLane,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

def InOrder (up : Bool) (x y : ℕ) := if up then x ≤ y else y ≤ x

theorem order_add {up : Bool} {x y a b : ℕ}
    (l : InOrder up x y) (r : InOrder up a b) : InOrder up (x+a) (y+b) := by
  cases up <;> exact Nat.add_le_add l r

theorem order_mul {up : Bool} {x y a b : ℕ}
    (l : InOrder up x y) (r : InOrder up a b) : InOrder up (x*a) (y*b) := by
  cases up <;> exact Nat.mul_le_mul l r

theorem order_sum {ι : Type} {I : Finset ι} {up : Bool} {x y : ι → ℕ}
    (h : ∀ i ∈ I, InOrder up (x i) (y i)) :
    InOrder up (∑ i ∈ I, x i) (∑ i ∈ I, y i) := by
  cases up <;> exact sum_le_sum h

def LawBox.Valid (o : LawBox) (z : Fin 11) (S : Miss) (f : Option (Fin 4)) :=
  o.M = freeCount S f ∧ o.d = must f ∧
  ∀ c h : Fin 34, ∀ m i : ℕ, c.val < o.C → h.val < o.H → m < o.M → i < 16 →
    let w := width c.val m
    let x := getCode w (o.T (c.val*o.M+m)) h.val i
    let y := numerator z S f c h m (decode i)
    lo w x ≤ y ∧ y ≤ hi w x ∧ hi w x ≤ 2 * cap m

theorem LawBox.Valid.entry {o : LawBox} {z : Fin 11} {S : Miss} {f : Option (Fin 4)}
    (v : o.Valid z S f) (up : Bool) (c h : Fin 34) (m i : ℕ)
    (hc : c.val < o.C) (hh : h.val < o.H) (hm : m < o.M) (hi' : i < 16) :
    InOrder up (numerator z S f c h m (decode i)) (field o.T o.M up c.val h.val m i) ∧
      field o.T o.M up c.val h.val m i ≤ 2 * cap m := by
  obtain ⟨a,b,d⟩ := v.2.2 c h m i hc hh hm hi'
  cases up
  · exact ⟨a,a.trans (b.trans d)⟩
  · exact ⟨b,d⟩

theorem LawBox.Valid.lane_order {o : LawBox} {z : Fin 11} {S : Miss} {f : Option (Fin 4)}
    (v : o.Valid z S f) (up : Bool) (e p : ℕ) (c h : Fin 34) (i : ℕ)
    (hc : c.val < o.C) (hh : h.val < o.H) (hi' : i < 16) :
    let A := band o.M c.val h.val o.d (exitLimit z e)
    let y := lane z S f c h p A (decode i)
    let t := directedLane o.T o.M o.d up (exitLimit z e) p c.val h.val i
    InOrder up y t ∧ t ≤ 2 * (∑ m ∈ A, (p-c.val).descFactorial m * cap m) := by
  intro A y t
  have upper (m : ℕ) (hm : m ∈ A) : m < o.M :=
    ((mem_Ico.mp hm).2.trans_le (min_le_left ..))
  unfold y t directedLane lane
  constructor
  · refine order_sum fun m hm => order_mul ?_ (v.entry up c h m i hc hh (upper m hm) hi').1
    cases up <;> exact le_rfl
  · rw [mul_sum]
    refine sum_le_sum fun m hm => ?_
    rw [mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (v.entry up c h m i hc hh (upper m hm) hi').2

theorem LawBox.Valid.extract {o : LawBox} {z : Fin 11} {S : Miss} {f : Option (Fin 4)}
    (v : o.Valid z S f) (up : Bool) (e : ℕ) (price : Fin 8 → ℕ)
    (i h : FirstState) (j : ℕ) (hc : i.1.val < o.C) (hh : h.1.val < o.H)
    (hj : j < 16) (hp : price i.2 ≤ 120) (old : 9 ≤ z.val → i.1.val ≤ 18)
    (ok : ∀ a, f = some a → a ∈ S) :
    let A := univ.filter (localCap 1 e z i h)
    let y := directedLane o.T o.M o.d up (exitLimit z e) (price i.2) i.1.val h.1.val j
    y < 2^322 ∧
      (if up then cost z S price i h A f (decode j) ≤ (y : ℚ) / 2^320
       else (y : ℚ) / 2^320 ≤ cost z S price i h A f (decode j)) := by
  intro A y
  let U := amounts (table z S price) f i h A
  have eq : U = band o.M i.1.val h.1.val o.d (exitLimit z e) := by
    rw [v.1,v.2.1]
    exact amounts_band z S f price e i h old ok
  have a := v.lane_order up e (price i.2) i.1 h.1 j hc hh hj
  dsimp only at a
  rw [← eq] at a
  refine ⟨lt_of_le_of_lt a.2 (doubled_lane i.1.val _ U hp (amounts_range ..)),?_⟩
  have b : InOrder up (lane z S f i.1 h.1 (price i.2) U (decode j)) y := a.1
  unfold cost
  cases up <;> simp only [InOrder,Bool.false_eq_true,if_false,if_true] at b ⊢
  · exact div_le_div_of_nonneg_right (by exact_mod_cast b) (by positivity)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast b) (by positivity)

def encode (D : Miss) : ℕ :=
  (if 0 ∈ D then 1 else 0) + (if 1 ∈ D then 2 else 0) +
    (if 2 ∈ D then 4 else 0) + (if 3 ∈ D then 8 else 0)

theorem encode_lt (D : Miss) : encode D < 16 := by
  unfold encode
  split_ifs <;> decide

theorem decode_encode (D : Miss) : decode (encode D) = D := by
  ext a
  fin_cases a <;> simp [decode,encode] <;> split_ifs <;> simp_all

theorem encode_decode (i : ℕ) (hi' : i < 16) : encode (decode i) = i := by
  interval_cases i <;> decide

theorem masks_sum {A : Type} [AddCommMonoid A] (f : Miss → A) :
    ∑ D, f D = ∑ i ∈ range 16, f (decode i) := by
  refine sum_bij' (fun D _ => encode D) (fun i _ => decode i)
    (fun D _ => mem_range.mpr (encode_lt D)) (fun _ _ => mem_univ _)
    (fun D _ => decode_encode D) (fun i hi' => encode_decode i (mem_range.mp hi')) ?_
  intro D _
  rw [decode_encode]

def dot (L : ℕ → ℕ → ℕ) (V c : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => L c h * (V / (2^1280)^h % (2^1280)) + dot L V c h

theorem dot_eq (B : ℕ → ℕ → ℕ → ℕ) (V c n : ℕ) :
    dot (fun i h => series 16 (2^1280) (B i h)) V c n =
      series 16 (2^1280) (fun j => ∑ h ∈ range n,
        B c h j * (V / (2^1280)^h % (2^1280))) := by
  induction n with
  | zero => simp [dot,series]
  | succ n ih =>
    rw [dot,ih,add_comm]
    unfold series
    rw [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    rw [sum_range_succ]
    ring
theorem radix0 : ∀ z : Fin 11, representative z = 0 → Paths.radix z.val = 255 := by
  decide +kernel

theorem radix1 : ∀ z : Fin 11, representative z = 1 → Paths.radix z.val = 255 := by
  decide +kernel

theorem radix2 : ∀ z : Fin 11, representative z = 2 → Paths.radix z.val = 1445 := by
  decide +kernel

theorem radix3 : ∀ z : Fin 11, representative z = 8 → Paths.radix z.val = 2025 := by
  decide +kernel

theorem box0_valid (z : Fin 11) (hz : representative z = 0) :
    box0.Valid z (bookSupport 0) none := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c h m i hc hh hm hi'
  have ml : m < 1 := hm
  exact cell_bound z (bookSupport 0) none poly0 255 19 1 34 t0
    (radix0 z hz) (poly0_eq z hz none) checked0 c h m i hc hh hm (by omega) hi'

theorem box1_valid (z : Fin 11) (hz : representative z = 1) :
    box1.Valid z (bookSupport 1) none := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c h m i hc hh hm hi'
  have ml : m < 15 := hm
  exact cell_bound z (bookSupport 1) none poly1 255 13 15 19 t1
    (radix1 z hz) (poly1_eq z hz none) checked1 c h m i hc hh hm (by omega) hi'

theorem box2_valid (z : Fin 11) (hz : representative z = 1) :
    box2.Valid z (bookSupport 1) (some 2) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c h m i hc hh hm hi'
  have ml : m < 14 := hm
  exact cell_bound z (bookSupport 1) (some 2) poly1 255 13 14 19 t2
    (radix1 z hz) (poly1_eq z hz (some 2)) checked2 c h m i hc hh hm (by omega) hi'

theorem box3_valid (z : Fin 11) (hz : representative z = 1) :
    box3.Valid z (bookSupport 1) (some 3) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c h m i hc hh hm hi'
  have ml : m < 14 := hm
  exact cell_bound z (bookSupport 1) (some 3) poly1 255 13 14 19 t3
    (radix1 z hz) (poly1_eq z hz (some 3)) checked3 c h m i hc hh hm (by omega) hi'

theorem box4_valid (z : Fin 11) (hz : representative z = 2) :
    box4.Valid z (bookSupport 2) none := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c h m i hc hh hm hi'
  have ml : m < 15 := hm
  exact cell_bound z (bookSupport 2) none poly2 1445 13 15 13 t4
    (radix2 z hz) (poly2_eq z hz none) checked4 c h m i hc hh hm (by omega) hi'

theorem box5_valid (z : Fin 11) (hz : representative z = 2) :
    box5.Valid z (bookSupport 2) (some 0) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c h m i hc hh hm hi'
  have ml : m < 14 := hm
  exact cell_bound z (bookSupport 2) (some 0) poly2 1445 13 14 13 t5
    (radix2 z hz) (poly2_eq z hz (some 0)) checked5 c h m i hc hh hm (by omega) hi'

theorem box6_valid (z : Fin 11) (hz : representative z = 2) :
    box6.Valid z (bookSupport 2) (some 1) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c h m i hc hh hm hi'
  have ml : m < 14 := hm
  exact cell_bound z (bookSupport 2) (some 1) poly2 1445 13 14 13 t6
    (radix2 z hz) (poly2_eq z hz (some 1)) checked6 c h m i hc hh hm (by omega) hi'

theorem box7_valid (z : Fin 11) (hz : representative z = 2) :
    box7.Valid z (bookSupport 2) (some 2) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c h m i hc hh hm hi'
  have ml : m < 14 := hm
  exact cell_bound z (bookSupport 2) (some 2) poly2 1445 13 14 13 t7
    (radix2 z hz) (poly2_eq z hz (some 2)) checked7 c h m i hc hh hm (by omega) hi'

theorem box8_valid (z : Fin 11) (hz : representative z = 2) :
    box8.Valid z (bookSupport 2) (some 3) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c h m i hc hh hm hi'
  have ml : m < 14 := hm
  exact cell_bound z (bookSupport 2) (some 3) poly2 1445 13 14 13 t8
    (radix2 z hz) (poly2_eq z hz (some 3)) checked8 c h m i hc hh hm (by omega) hi'

theorem box9_valid (z : Fin 11) (hz : representative z = 8) :
    box9.Valid z (bookSupport 3) none := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c h m i hc hh hm hi'
  have ml : m < 15 := hm
  exact cell_bound z (bookSupport 3) none poly3 2025 13 15 13 t9
    (radix3 z hz) (poly3_eq z hz none) checked9 c h m i hc hh hm (by omega) hi'

theorem box10_valid (z : Fin 11) (hz : representative z = 8) :
    box10.Valid z (bookSupport 3) (some 0) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c h m i hc hh hm hi'
  have ml : m < 14 := hm
  exact cell_bound z (bookSupport 3) (some 0) poly3 2025 13 14 13 t10
    (radix3 z hz) (poly3_eq z hz (some 0)) checked10 c h m i hc hh hm (by omega) hi'

theorem box11_valid (z : Fin 11) (hz : representative z = 8) :
    box11.Valid z (bookSupport 3) (some 1) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c h m i hc hh hm hi'
  have ml : m < 14 := hm
  exact cell_bound z (bookSupport 3) (some 1) poly3 2025 13 14 13 t11
    (radix3 z hz) (poly3_eq z hz (some 1)) checked11 c h m i hc hh hm (by omega) hi'

theorem box12_valid (z : Fin 11) (hz : representative z = 8) :
    box12.Valid z (bookSupport 3) (some 2) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c h m i hc hh hm hi'
  have ml : m < 14 := hm
  exact cell_bound z (bookSupport 3) (some 2) poly3 2025 13 14 13 t12
    (radix3 z hz) (poly3_eq z hz (some 2)) checked12 c h m i hc hh hm (by omega) hi'

theorem box13_valid (z : Fin 11) (hz : representative z = 8) :
    box13.Valid z (bookSupport 3) (some 3) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c h m i hc hh hm hi'
  have ml : m < 14 := hm
  exact cell_bound z (bookSupport 3) (some 3) poly3 2025 13 14 13 t13
    (radix3 z hz) (poly3_eq z hz (some 3)) checked13 c h m i hc hh hm (by omega) hi'

theorem digit1280_eq (x i : ℕ) :
    digit1280 x i = x / (2^1280)^i % (2^1280) := by
  rw [digit1280,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]

theorem dot_digit (L : ℕ → ℕ → ℕ) (V c n : ℕ) :
    dot L V c (n+1) = L c n * digit1280 V n + dot L V c n := by
  rw [dot,digit1280_eq]

def growth (t : ℕ) := 2^(200+15*t)

theorem finite_bound {ι : Type} (I : Finset ι) (f : ι → ℕ) (k v : ℕ)
    (size : I.card ≤ k) (h : ∀ i ∈ I, f i ≤ v) :
    ∑ i ∈ I, f i ≤ k * v := by
  refine (sum_le_sum h).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ size

theorem range_bound (n : ℕ) (f : ℕ → ℕ) (k v : ℕ)
    (size : n ≤ k) (h : ∀ i < n, f i ≤ v) :
    ∑ i ∈ range n, f i ≤ k * v :=
  finite_bound _ _ _ _ (by rwa [card_range]) (fun i hi => h i (mem_range.mp hi))

theorem rate_bound (s t : ℕ) :
    16 * (16 * (32 * (2^322 * growth t) * 2^(352+s))) =
      growth (t+1) * 2^(672+s) := by
  unfold growth
  rw [show (16 : ℕ) = 2^4 by decide,show (32 : ℕ) = 2^5 by decide]
  simp only [← pow_add]
  congr 1
  omega

theorem space_bound (s t : ℕ) (hs : s ≤ 231) (ht : t ≤ 10) :
    16 * (16 * (32 * (2^322 * growth t)) * (16 * 2^(352+s))) < 2^1280 := by
  unfold growth
  rw [show (16 : ℕ) = 2^4 by decide,show (32 : ℕ) = 2^5 by decide]
  simp only [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem dot_bounds {ι : Type} (I : Finset ι) (f g : ι → ℕ → ℕ)
    (s t : ℕ) (hs : s ≤ 231) (ht : t ≤ 10) (size : I.card ≤ 16)
    (hf : ∀ a ∈ I, ∀ i < 16, f a i ≤ 32 * (2^322 * growth t))
    (hg : ∀ a ∈ I, ∀ i < 16, g a i ≤ 2^(352+s)) :
    let x := ∑ a ∈ I, series 16 (2^1280) (f a) * reverseSeries 16 (2^1280) (g a)
    digit1280 x 15 = (∑ a ∈ I, ∑ i ∈ range 16, f a i * g a i) ∧
    digit1280 x 15 ≤ growth (t+1) * 2^(672+s) := by
  intro x
  have safe := space_bound s t hs ht
  have eq : digit1280 x 15 = ∑ a ∈ I, ∑ i ∈ range 16, f a i * g a i := by
    rw [digit1280_eq]
    refine dot_sum I 16 _ f g (by decide) (lt_of_le_of_lt ?_ safe)
    exact finite_bound _ _ _ _ size fun a ha =>
      Nat.mul_le_mul (range_bound _ _ _ _ le_rfl (hf a ha))
        (range_bound _ _ _ _ le_rfl (hg a ha))
  refine ⟨eq,?_⟩
  rw [eq,← rate_bound]
  exact finite_bound _ _ _ _ size fun a ha =>
    range_bound _ _ _ _ le_rfl fun i hi => Nat.mul_le_mul (hf a ha i hi) (hg a ha i hi)

theorem rounded_eq (up : Bool) (den v : ℕ) :
    rounded up den v = (v + up.toNat * (2^den-1)) / 2^den :=
  Nat.shiftRight_eq_div_pow ..

theorem rounded_bound (up : Bool) (den v a : ℕ) (h : v ≤ a * 2^den) :
    rounded up den v ≤ a := by
  have pos : 0 < (2 : ℕ)^den := by positivity
  rw [rounded_eq,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul pos,Nat.succ_mul]
  cases up <;> simp <;> omega

theorem rounded_dir (up : Bool) (den v : ℕ) :
    InOrder up v (rounded up den v * 2^den) := by
  rw [rounded_eq]
  cases up
  · simpa [InOrder] using Nat.div_mul_le_self v (2^den)
  · have pos : 0 < (2 : ℕ)^den := by positivity
    have e := Nat.mod_add_div (v + (2^den-1)) (2^den)
    have l := Nat.mod_lt (v + (2^den-1)) pos
    rw [mul_comm (2^den)] at e
    simp [InOrder]
    omega

theorem output_eq (F : ℕ → ℕ) (up : Bool) (den n : ℕ) :
    output F up den n =
      series n (2^1280) (fun c => rounded up den (digit1280 (F c) 15)) := by
  induction n with
  | zero => simp [output,series]
  | succ n ih =>
    rw [output,ih,Nat.shiftLeft_eq,pow_mul,add_comm]
    exact (sum_range_succ _ _).symm

theorem output_digit (F : ℕ → ℕ) (up : Bool) (den n t : ℕ) (ht : t ≤ 10)
    (bound : ∀ c < n, digit1280 (F c) 15 ≤ growth (t+1) * 2^den)
    (c : ℕ) (hc : c < n) :
    let y := digit1280 (output F up den n) c
    y ≤ growth (t+1) ∧ InOrder up (digit1280 (F c) 15) (y * 2^den) := by
  have lim : growth (t+1) < 2^1280 :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have h (i : ℕ) (hi' : i < n) := rounded_bound up _ _ _ (bound i hi')
  intro y
  have eq : y = rounded up den (digit1280 (F c) 15) := by
    unfold y
    rw [digit1280_eq,output_eq]
    exact extract_series _ _ _ (fun i hi' => lt_of_le_of_lt (h i hi') lim) _ hc
  rw [eq]
  exact ⟨h c hc,rounded_dir ..⟩

theorem initial_digit (X W : ℕ → ℕ) (hX : ∀ c < 34, X c ≤ growth 11)
    (hW : ∑ i ∈ range 34, W i = 32^29) :
    digit1280 (series 34 (2^1280) X * reverseSeries 34 (2^1280) W) 33 =
      ∑ i ∈ range 34, X i * W i := by
  have safe : (∑ i ∈ range 34, X i) * ∑ i ∈ range 34, W i < 2^1280 := by
    rw [hW]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right (32^29) (range_bound _ _ _ _ le_rfl hX))
      (by decide +kernel)
  have v := dot_sum ({0} : Finset ℕ) 34 (2^1280) (fun _ => X) (fun _ => W)
    (by decide) (by simpa using safe)
  rw [digit1280_eq]
  simpa only [sum_singleton] using v

/-- A nonnegative rational enclosed on the selected side by a scaled integer. -/
def Directed (up : Bool) (k : ℕ) (x : ℚ) (v : ℕ) :=
  0 ≤ x ∧ if up then x ≤ (v : ℚ) / 2^k else (v : ℚ) / 2^k ≤ x

namespace Directed
variable {up : Bool} {k l : ℕ} {x y : ℚ} {v w : ℕ}

theorem exact_value (up : Bool) (k v : ℕ) :
    Directed up k ((v : ℚ) / 2^k) v := by
  refine ⟨by positivity,?_⟩
  split <;> exact le_rfl

theorem zero (up : Bool) (k : ℕ) : Directed up k 0 0 := by
  simpa using exact_value up k 0

theorem add (h : Directed up k x v) (g : Directed up k y w) :
    Directed up k (x+y) (v+w) := by
  refine ⟨add_nonneg h.1 g.1,?_⟩
  rw [Nat.cast_add,add_div]
  cases up <;> exact add_le_add h.2 g.2

theorem sum {ι : Type} (I : Finset ι) (X : ι → ℚ) (V : ι → ℕ)
    (h : ∀ i ∈ I, Directed up k (X i) (V i)) :
    Directed up k (∑ i ∈ I, X i) (∑ i ∈ I, V i) := by
  refine ⟨sum_nonneg (fun i hi => (h i hi).1),?_⟩
  rw [Nat.cast_sum,sum_div]
  cases up <;> exact sum_le_sum (fun i hi => (h i hi).2)

theorem mul (h : Directed up k x v) (g : Directed up l y w) :
    Directed up (k+l) (x*y) (v*w) := by
  refine ⟨mul_nonneg h.1 g.1,?_⟩
  rw [Nat.cast_mul,pow_add,← div_mul_div_comm]
  cases up
  · exact mul_le_mul h.2 g.2 (by positivity) h.1
  · exact mul_le_mul h.2 g.2 g.1 (by positivity)

theorem round (h : Directed up (k+l) x v) :
    Directed up k x (rounded up l v) := by
  have r := rounded_dir up l v
  have e : ((rounded up l v * 2^l : ℕ) : ℚ) / 2^(k+l) =
      (rounded up l v : ℚ) / 2^k := by
    push_cast
    rw [pow_add]
    field_simp
  refine ⟨h.1,?_⟩
  rw [← e]
  cases up <;> simp only [InOrder,Bool.false_eq_true,if_false,if_true] at r ⊢
  · exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast r) (by positivity)) h.2
  · exact le_trans h.2 (div_le_div_of_nonneg_right (by exact_mod_cast r) (by positivity))

end Directed

theorem action_bounds {ι : Type} (I : Finset ι) (n : ℕ)
    (up : Bool) (s t : ℕ) (hs : s ≤ 231) (ht : t ≤ 10) (size : I.card ≤ 16)
    (hn : n ≤ 32) (K : ι → ℕ → ℕ → ℕ) (V G : ι → ℕ → ℕ)
    (x : ι → ℕ → ℕ → ℚ) (y p : ι → ℕ → ℚ)
    (hk : ∀ a ∈ I, ∀ h < n, ∀ i < 16, K a h i ≤ 2^322 ∧
      Directed up 320 (x a h i) (K a h i))
    (hv : ∀ a ∈ I, ∀ h < n, V a h ≤ growth t ∧ Directed up 200 (y a h) (V a h))
    (hg : ∀ a ∈ I, ∀ i < 16, G a i ≤ 2^(352+s) ∧ Directed up (352+s) (p a i) (G a i)) :
    let F := fun a i => ∑ h ∈ range n, K a h i * V a h
    let acc := ∑ a ∈ I, series 16 (2^1280) (F a) * reverseSeries 16 (2^1280) (G a)
    digit1280 acc 15 ≤ growth (t+1) * 2^(672+s) ∧
      Directed up (200+(672+s))
        (∑ a ∈ I, ∑ i ∈ range 16, (∑ h ∈ range n, x a h i * y a h) * p a i)
        (digit1280 acc 15) := by
  intro F acc
  have hf (a : ι) (ha : a ∈ I) (i : ℕ) (hi' : i < 16) :
      F a i ≤ 32 * (2^322 * growth t) :=
    range_bound _ _ _ _ hn fun h hh =>
      Nat.mul_le_mul (hk a ha h hh i hi').1 (hv a ha h hh).1
  obtain ⟨e,b⟩ := dot_bounds I F G s t hs ht size hf fun a ha i hi' => (hg a ha i hi').1
  refine ⟨b,?_⟩
  unfold acc
  rw [e,show 200+(672+s) = 320+200+(352+s) by omega]
  refine Directed.sum _ _ _ fun a ha => Directed.sum _ _ _ fun i hi' => ?_
  have hi16 := mem_range.mp hi'
  refine Directed.mul ?_ (hg a ha i hi16).2
  exact Directed.sum _ _ _ fun h hh =>
    (hk a ha h (mem_range.mp hh) i hi16).2.mul (hv a ha h (mem_range.mp hh)).2

namespace Raw

def tariff (a : Raw) := UnionLaw.Certified.tariff a.block a.fee a.guard a.front

theorem block_eq (a : Raw) (z : Fin 11) (f : Fin 8) :
    a.tariff.blockPrice z f = a.block z.val (Tariff.group f) :=
  UnionLaw.Certified.block_eq ..

def Valid (a : Raw) :=
  (∀ z : Fin 11, ∀ g, a.block z.val g ≤ 120) ∧
  (∀ i : Fin 44, a.fee i.val ≤ 2^88) ∧
  ∑ i, a.front i ≤ 2^224

theorem renorm (v k : ℕ) (hk : k ≤ 7) :
    ((v * 2^(7-k) : ℕ) : ℚ) / 2^231 = (v : ℚ) / 2^224 / 2^k := by
  interval_cases k <;> norm_num <;> ring

theorem normal_eq (a : Raw) : (a.normal : ℚ) / 2^231 = a.tariff.initial.normal := by
  rw [normal,Nat.cast_add,Nat.cast_sum,add_div,sum_div,Front.normal]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun z _ => ?_)
  · change _ = (a.front 0 : ℚ) / 2^224
    simpa only [Nat.sub_zero,pow_zero,div_one] using renorm (a.front 0) 0 (by decide)
  · rw [show 5-z.val = 7-(z.val+2) by omega]
    exact renorm _ _ (by omega)

theorem force_eq (a : Raw) (j s : ℕ) :
    (a.force j s : ℚ) / 2^231 = a.tariff.initial.force j s := by
  rw [force,Nat.cast_sum,sum_div,Front.force]
  refine sum_congr rfl fun z _ => ?_
  split
  · rw [show 5-z.val = 7-(z.val+2) by omega]
    exact renorm _ _ (by omega)
  · simp

theorem free_eq (a : Raw) (j s : ℕ) :
    (a.free j s : ℚ) / 2^231 = a.tariff.initial.free j s := by
  rw [free,Nat.cast_sum,sum_div,Front.free]
  refine sum_congr rfl fun z _ => ?_
  rw [Nat.cast_sum,sum_div]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  split
  · rw [show 6-i = 7-(i+1) by omega]
    exact renorm _ _ (by omega)
  · simp

theorem conserve (a : Raw) (j : ℕ) (hj : j ≤ 35) :
    a.normal + (∑ z, ∑ i, a.free j (Front.slot z i)) +
      (∑ z, ∑ i, a.force j (Front.slot z i)) = (∑ i, a.front i) * 2^7 := by
  have h := a.tariff.initial.conserve j hj
  simp only [← normal_eq,← free_eq,← force_eq,← sum_div,← add_div] at h
  change _ = (a.front 0 : ℚ) / 2^224 + ∑ z : Fin 6, (a.front z.succ : ℚ) / 2^224 at h
  rw [← sum_div,← add_div] at h
  have h' : ((a.normal : ℚ) + (∑ z, ∑ i, (a.free j (Front.slot z i) : ℚ)) +
        (∑ z, ∑ i, (a.force j (Front.slot z i) : ℚ))) =
      (∑ i, (a.front i : ℚ)) * 2^7 := by
    conv_rhs => lhs; rw [Fin.sum_univ_succ]
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    linarith
  exact_mod_cast h'

def slots (a : Raw) (j : ℕ) (z : Fin 11) :=
  (a.tariff.rates 1).slots a.tariff.initial j z

theorem weight_eq (a : Raw) (j : ℕ) (z : Fin 11) (D : Miss) :
    (a.weight z D : ℚ) / 2^352 = (a.slots j z).weight D := by
  have price (i : Fin 4) :
      (if i ∈ D then (a.fee (Front.slot z i) : ℚ) else 2^88) / 2^88 =
      if i ∈ D then (a.slots j z).cost i else 1 := by
    split
    · rfl
    · exact div_self (by positivity)
  have e := prod_congr (s₁ := univ) rfl (fun i _ => price i)
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul,← prod_filter] at e
  simp only [filter_mem_eq_inter,univ_inter] at e
  unfold weight Slots.weight
  push_cast
  exact e

theorem changed_eq (a : Raw) (j : ℕ) (z : Fin 11) (D : Miss) :
    (a.changed j z D : ℚ) / 2^583 = (a.slots j z).freeWeight D := by
  rw [changed,Nat.cast_sum,sum_div,Slots.freeWeight]
  simp only [show seedSlot = Front.slot from rfl]
  refine sum_congr rfl fun i _ => ?_
  have eq : (a.slots j z).free i = (a.free j (Front.slot z i) : ℚ) / 2^231 :=
    (a.free_eq j _).symm
  rw [eq,← weight_eq,Nat.cast_mul,div_mul_div_comm,← pow_add]

theorem Valid.weight {a : Raw} (v : a.Valid) (z : Fin 11) (D : Miss) :
    a.weight z D ≤ 2^352 := by
  have h (i : Fin 4) (_ : i ∈ univ) :
      (if i ∈ D then a.fee (Front.slot z i) else 2^88) ≤ 2^88 := by
    split
    · exact v.2.1 ⟨Front.slot z i, by unfold Front.slot; omega⟩
    · exact le_rfl
  unfold Raw.weight
  refine le_trans (prod_le_prod' h) ?_
  rw [prod_const,card_univ,Fintype.card_fin,← pow_mul]

theorem Valid.total {a : Raw} (v : a.Valid) (j : ℕ) (hj : j ≤ 35) :
    a.normal + (∑ z, ∑ i, a.free j (Front.slot z i)) +
      (∑ z, ∑ i, a.force j (Front.slot z i)) ≤ 2^231 := by
  rw [conserve a j hj]
  exact Nat.mul_le_mul_right (2^7) v.2.2

theorem Valid.changed {a : Raw} (v : a.Valid) (j : ℕ) (hj : j ≤ 35)
    (z : Fin 11) (D : Miss) : a.changed j z D ≤ 2^583 := by
  have hh := v.total j hj
  have part : ∑ i, a.free j (Front.slot z i) ≤ 2^231 := by
    refine le_trans (single_le_sum (f := fun b => ∑ i, a.free j (Front.slot b i))
      (fun _ _ => Nat.zero_le _) (mem_univ z)) ?_
    omega
  unfold Raw.changed
  refine le_trans (sum_le_sum fun i _ => Nat.mul_le_mul_left _ (v.weight z (D.erase i))) ?_
  rw [← sum_mul]
  exact Nat.mul_le_mul_right (2^352) part

end Raw
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1400
set_option Elab.async false

def selectBox (z : Fin 11) (f : Option (Fin 4)) :=
  if z.val = 0 then box0
  else if z.val = 1 then
    match f with
    | none => box1
    | some i => if i.val = 2 then box2 else box3
  else if z.val < 8 then
    match f with
    | none => box4
    | some i => if i.val = 0 then box5 else if i.val = 1 then box6
      else if i.val = 2 then box7 else box8
  else
    match f with
    | none => box9
    | some i => if i.val = 0 then box10 else if i.val = 1 then box11
      else if i.val = 2 then box12 else box13

theorem shapes : ∀ z : Fin 11, ∀ f, (selectBox z f).C = fromCount z ∧
    (selectBox z f).H = toCount z ∧ fromCount z ≤ 34 ∧ toCount z ≤ 32 ∧
    (9 ≤ z.val → fromCount z ≤ 19) := by decide +kernel

theorem hasSlot : ∀ z : Fin 11, ∀ i : Fin 4,
    forcedBook z i = if i ∈ Tariff.support 1 z then some i else none := by decide +kernel

theorem supportedBook (z : Fin 11) (f : Option (Fin 4))
    (ok : ∀ a, f = some a → a ∈ Tariff.support 1 z) :
    (selectBox z f).Valid z (Tariff.support 1 z) f := by
  fin_cases z
  · have hz : representative 0 = 0 := by decide +kernel
    have hs : Tariff.support 1 0 = bookSupport 0 := by decide +kernel
    change (selectBox 0 f).Valid 0 (Tariff.support 1 0) f
    rw [hs]
    cases f with
    | none => exact box0_valid _ hz
    | some i =>
      fin_cases i
      · exact False.elim ((show (0 : Fin 4) ∉ Tariff.support 1 0 by decide +kernel) (ok _ rfl))
      · exact False.elim ((show (1 : Fin 4) ∉ Tariff.support 1 0 by decide +kernel) (ok _ rfl))
      · exact False.elim ((show (2 : Fin 4) ∉ Tariff.support 1 0 by decide +kernel) (ok _ rfl))
      · exact False.elim ((show (3 : Fin 4) ∉ Tariff.support 1 0 by decide +kernel) (ok _ rfl))
  · have hz : representative 1 = 1 := by decide +kernel
    have hs : Tariff.support 1 1 = bookSupport 1 := by decide +kernel
    change (selectBox 1 f).Valid 1 (Tariff.support 1 1) f
    rw [hs]
    cases f with
    | none => exact box1_valid _ hz
    | some i =>
      fin_cases i
      · exact False.elim ((show (0 : Fin 4) ∉ Tariff.support 1 1 by decide +kernel) (ok _ rfl))
      · exact False.elim ((show (1 : Fin 4) ∉ Tariff.support 1 1 by decide +kernel) (ok _ rfl))
      · exact box2_valid _ hz
      · exact box3_valid _ hz
  · have hz : representative 2 = 2 := by decide +kernel
    have hs : Tariff.support 1 2 = bookSupport 2 := by decide +kernel
    change (selectBox 2 f).Valid 2 (Tariff.support 1 2) f
    rw [hs]
    cases f with
    | none => exact box4_valid _ hz
    | some i =>
      fin_cases i
      · exact box5_valid _ hz
      · exact box6_valid _ hz
      · exact box7_valid _ hz
      · exact box8_valid _ hz
  · have hz : representative 3 = 2 := by decide +kernel
    have hs : Tariff.support 1 3 = bookSupport 2 := by decide +kernel
    change (selectBox 3 f).Valid 3 (Tariff.support 1 3) f
    rw [hs]
    cases f with
    | none => exact box4_valid _ hz
    | some i =>
      fin_cases i
      · exact box5_valid _ hz
      · exact box6_valid _ hz
      · exact box7_valid _ hz
      · exact box8_valid _ hz
  · have hz : representative 4 = 2 := by decide +kernel
    have hs : Tariff.support 1 4 = bookSupport 2 := by decide +kernel
    change (selectBox 4 f).Valid 4 (Tariff.support 1 4) f
    rw [hs]
    cases f with
    | none => exact box4_valid _ hz
    | some i =>
      fin_cases i
      · exact box5_valid _ hz
      · exact box6_valid _ hz
      · exact box7_valid _ hz
      · exact box8_valid _ hz
  · have hz : representative 5 = 2 := by decide +kernel
    have hs : Tariff.support 1 5 = bookSupport 2 := by decide +kernel
    change (selectBox 5 f).Valid 5 (Tariff.support 1 5) f
    rw [hs]
    cases f with
    | none => exact box4_valid _ hz
    | some i =>
      fin_cases i
      · exact box5_valid _ hz
      · exact box6_valid _ hz
      · exact box7_valid _ hz
      · exact box8_valid _ hz
  · have hz : representative 6 = 2 := by decide +kernel
    have hs : Tariff.support 1 6 = bookSupport 2 := by decide +kernel
    change (selectBox 6 f).Valid 6 (Tariff.support 1 6) f
    rw [hs]
    cases f with
    | none => exact box4_valid _ hz
    | some i =>
      fin_cases i
      · exact box5_valid _ hz
      · exact box6_valid _ hz
      · exact box7_valid _ hz
      · exact box8_valid _ hz
  · have hz : representative 7 = 2 := by decide +kernel
    have hs : Tariff.support 1 7 = bookSupport 2 := by decide +kernel
    change (selectBox 7 f).Valid 7 (Tariff.support 1 7) f
    rw [hs]
    cases f with
    | none => exact box4_valid _ hz
    | some i =>
      fin_cases i
      · exact box5_valid _ hz
      · exact box6_valid _ hz
      · exact box7_valid _ hz
      · exact box8_valid _ hz
  · have hz : representative 8 = 8 := by decide +kernel
    have hs : Tariff.support 1 8 = bookSupport 3 := by decide +kernel
    change (selectBox 8 f).Valid 8 (Tariff.support 1 8) f
    rw [hs]
    cases f with
    | none => exact box9_valid _ hz
    | some i =>
      fin_cases i
      · exact box10_valid _ hz
      · exact box11_valid _ hz
      · exact box12_valid _ hz
      · exact box13_valid _ hz
  · have hz : representative 9 = 8 := by decide +kernel
    have hs : Tariff.support 1 9 = bookSupport 3 := by decide +kernel
    change (selectBox 9 f).Valid 9 (Tariff.support 1 9) f
    rw [hs]
    cases f with
    | none => exact box9_valid _ hz
    | some i =>
      fin_cases i
      · exact box10_valid _ hz
      · exact box11_valid _ hz
      · exact box12_valid _ hz
      · exact box13_valid _ hz
  · have hz : representative 10 = 8 := by decide +kernel
    have hs : Tariff.support 1 10 = bookSupport 3 := by decide +kernel
    change (selectBox 10 f).Valid 10 (Tariff.support 1 10) f
    rw [hs]
    cases f with
    | none => exact box9_valid _ hz
    | some i =>
      fin_cases i
      · exact box10_valid _ hz
      · exact box11_valid _ hz
      · exact box12_valid _ hz
      · exact box13_valid _ hz

abbrev StatePrice := Bool → FirstState → ℚ

theorem book_ok (z : Fin 11) (u : Part) :
    ∀ i, book z u = some i → i ∈ Tariff.support 1 z := by
  rcases u with (_|_)|_ <;> simp [book,hasSlot]

theorem pass_iff (j : ℕ) (z : Fin 11) (D : Miss) (i h : FirstState) :
    Slots.pass j z D i h ↔ (∀ a : Fin 4, Front.slot z a = j → a ∈ D) ∧
      h.2 = flag i.2 (hit j z D) := by
  unfold Slots.pass hit flag Front.slot seedSlot
  rw [Fin.ext_iff]

theorem revPack_eq (f : ℕ → ℕ) (n : ℕ) :
    revPack f n = reverseSeries n (2^1280) f := by
  induction n with
  | zero => simp [revPack,reverseSeries]
  | succ n ih =>
    rw [revPack,ih,Nat.shiftLeft_eq]
    unfold reverseSeries
    rw [sum_range_succ,sum_mul,Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
    refine congrArg (· + f n) (sum_congr rfl fun i hi' => ?_)
    have hi' := mem_range.mp hi'
    rw [show n-i = n-1-i+1 by omega,pow_succ (2^1280) (n-1-i),mul_assoc]

theorem seven_eq (A : Part → ℕ) : seven A = ∑ u, A u := by
  simp [seven,Fintype.sum_sum_type,Fintype.sum_option,Fin.sum_univ_succ]

namespace Raw
variable (a : Raw) (j : ℕ) (z : Fin 11)

def piece (up : Bool) (limit : ℕ) (special head : Bool) (f : Fin 8)
    (V : PackedState) (c : ℕ) (u : Part) (d : Bool) :=
  let o := selectBox z (book z u)
  let p := a.block z.val (Tariff.group f)
  let P := revPack (a.price j z special head u d) 16
  if P = 0 then 0 else
    dot (layer o.T o.M o.d up (exitLimit z limit) p) (V (carry u) (flag f d)) c (toCount z) * P

def action (up : Bool) (limit : ℕ) (special head : Bool) (f : Fin 8)
    (V : PackedState) (c : ℕ) :=
  seven fun u => a.piece j z up limit special head f V c u true +
    a.piece j z up limit special head f V c u false

def step (up : Bool) (limit : ℕ) (special head : Bool) (V : PackedState) (f : Fin 8) :=
  output (a.action j z up limit special head f V) up (672+extra special) (fromCount z)

end Raw

abbrev Arm := Part × Bool

def rowIndex (c : ℕ) (f : Fin 8) : FirstState := (⟨c%34,Nat.mod_lt _ (by decide)⟩,f)

theorem rowIndex_val (c : ℕ) (f : Fin 8) (hc : c < 34) : (rowIndex c f).1.val = c :=
  Nat.mod_eq_of_lt hc

def Tracks (up : Bool) (t n : ℕ) (V : PackedState) (r : StatePrice) :=
  ∀ b f, ∀ h < n, digit1280 (V b f) h ≤ growth t ∧
    Directed up 200 (r b (rowIndex h f)) (digit1280 (V b f) h)

namespace Raw
variable (a : Raw) (j : ℕ) (z : Fin 11)

theorem Valid.charge {a : Raw} (v : a.Valid) (j : ℕ) (z : Fin 11) (hj : j ≤ 35)
    (special head : Bool) (D : Miss) (u : Part) :
    a.charge j z special head D u ≤ 2^(352+extra special) := by
  have w := v.weight z D
  have tot := v.total j hj
  have nm : a.normal ≤ 2^231 := by omega
  have ff (i : Fin 4) : a.force j (Front.slot z i) ≤ 2^231 := by
    have h1 := single_le_sum (f := fun b => ∑ k, a.force j (Front.slot b k))
      (fun _ _ => Nat.zero_le _) (mem_univ z)
    have h2 := single_le_sum (f := fun k => a.force j (Front.slot z k))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have mul (p : ℕ) (hp : p ≤ 2^231) : p * a.weight z D ≤ 2^583 :=
    show p * a.weight z D ≤ 2^231 * 2^352 from Nat.mul_le_mul hp w
  cases special
  · rcases u with (_|_)|(_|_) <;> simp only [Raw.charge,extra,Bool.false_eq_true,
      if_false,Bool.false_and,Nat.add_zero] <;> first | exact w | exact Nat.zero_le _
  · change _ ≤ 2^583
    rcases u with (_|i)|(_|_)
    · exact v.changed j hj z D
    · rw [Raw.charge]
      split
      · exact mul _ (ff i)
      · exact Nat.zero_le _
    · cases head
      · exact Nat.zero_le _
      · exact mul _ nm
    · exact mul (2^231) le_rfl

def laneCost (limit : ℕ) (i : FirstState) (u : Part) (h : FirstState) (D : Miss) :=
  cost z (Tariff.support 1 z) (a.tariff.blockPrice z) i h
    (univ.filter (localCap 1 limit z i h)) (book z u) D

def kernelAt (up : Bool) (limit : ℕ) (i : FirstState) (b : Arm) (h m : ℕ) :=
  let o := selectBox z (book z b.1)
  directedLane o.T o.M o.d up (exitLimit z limit) (a.block z.val (Tariff.group i.2)) i.1.val h m

def destination (i : FirstState) (b : Arm) (h : ℕ) := rowIndex h (flag i.2 b.2)

theorem lane_bound (v : a.Valid) (up : Bool) (limit : ℕ) (i : FirstState)
    (hi' : i.1.val < fromCount z) (b : Arm) (h m : ℕ) (hh : h < toCount z) (hm : m < 16) :
    a.kernelAt z up limit i b h m ≤ 2^322 ∧
      Directed up 320 (a.laneCost z limit i b.1 (destination i b h) (decode m))
        (a.kernelAt z up limit i b h m) := by
  have ok := book_ok z b.1
  have box := supportedBook z _ ok
  obtain ⟨l,r,_,height,old⟩ := shapes z (book z b.1)
  have heq : (destination i b h).1.val = h := rowIndex_val _ _ (by omega)
  have pr : a.tariff.blockPrice z i.2 ≤ 120 := by
    rw [block_eq]
    exact v.1 z _
  have e := box.extract up limit (a.tariff.blockPrice z) i (destination i b h) m
    (by rw [l]; exact hi') (by rw [r,heq];exact hh) hm pr
    (fun ge => Nat.lt_succ_iff.mp (hi'.trans_le (old ge))) ok
  dsimp only at e
  rw [heq,block_eq] at e
  exact ⟨e.1.le,⟨by unfold laneCost cost; positivity,e.2⟩⟩

def successor (V : PackedState) (i : FirstState) (b : Arm) (h : ℕ) :=
  digit1280 (V (carry b.1) (flag i.2 b.2)) h

def accumulated (up : Bool) (limit : ℕ) (i : FirstState) (V : PackedState) (b : Arm) (m : ℕ) :=
  ∑ h ∈ range (toCount z), a.kernelAt z up limit i b h m * successor V i b h

theorem piece_eq (up : Bool) (limit : ℕ) (special head : Bool) (i : FirstState)
    (V : PackedState) (u : Part) (d : Bool) :
    a.piece j z up limit special head i.2 V i.1.val u d =
      series 16 (2^1280) (a.accumulated z up limit i V (u,d)) *
        reverseSeries 16 (2^1280) (a.price j z special head u d) := by
  unfold piece
  dsimp only
  rw [revPack_eq]
  split
  · next zero => rw [zero,mul_zero]
  · have eq (T : ℕ → ℕ) (M b k p : ℕ) :
        layer T M b up k p =
        fun c h => series 16 (2^1280) (directedLane T M b up k p c h) :=
      funext fun c => funext fun h => layer_eq ..
    rw [eq,dot_eq]
    unfold accumulated kernelAt successor
    simp only [digit1280_eq]

theorem action_eq (up : Bool) (limit : ℕ) (special head : Bool) (i : FirstState)
    (V : PackedState) :
    a.action j z up limit special head i.2 V i.1.val =
      ∑ b : Arm, series 16 (2^1280) (a.accumulated z up limit i V b) *
        reverseSeries 16 (2^1280) (a.price j z special head b.1 b.2) := by
  rw [action,seven_eq,Fintype.sum_prod_type]
  exact sum_congr rfl fun u _ => by rw [Fintype.sum_bool,piece_eq,piece_eq]

end Raw

namespace Raw
variable (a : Raw) (j : ℕ) (z : Fin 11)

def paid (special head : Bool) (u : Part) (D : Miss) :=
  (a.charge j z special head D u : ℚ) / 2^(352+extra special)

def armAction (limit : ℕ) (special head : Bool) (i : FirstState) (r : StatePrice) :=
  ∑ b : Arm, ∑ m ∈ range 16,
    (∑ h ∈ range (toCount z), a.laneCost z limit i b.1 (destination i b h) (decode m) *
      r (carry b.1) (destination i b h)) *
    ((a.price j z special head b.1 b.2 m : ℚ) / 2^(352+extra special))

theorem step_bounds (v : a.Valid) (hj : j ≤ 35) (up : Bool) (limit : ℕ)
    (special head : Bool) (t : ℕ) (ht : t ≤ 10)
    (V : PackedState) (r : StatePrice) (tr : Tracks up t (toCount z) V r)
    (f : Fin 8) (c : ℕ) (hc : c < fromCount z) :
    let y := digit1280 (a.step j z up limit special head V f) c
    y ≤ growth (t+1) ∧ Directed up 200 (a.armAction j z limit special head (rowIndex c f) r) y := by
  obtain ⟨_,_,fromH,toH,_⟩ := shapes z none
  let F := a.action j z up limit special head f V
  have act (n : ℕ) (hn : n < fromCount z) :
      digit1280 (F n) 15 ≤ growth (t+1) * 2^(672+extra special) ∧
      Directed up (200+(672+extra special))
        (a.armAction j z limit special head (rowIndex n f) r) (digit1280 (F n) 15) := by
    let i := rowIndex n f
    have ix : i.1.val = n := rowIndex_val _ _ (hn.trans_le fromH)
    have eq := a.action_eq j z up limit special head i V
    rw [ix] at eq
    change F n = _ at eq
    rw [eq]
    refine action_bounds univ (toCount z) up (extra special) t
      (by unfold extra; split <;> omega) ht (by decide +kernel) toH
      (a.kernelAt z up limit i) (successor V i)
      (fun b => a.price j z special head b.1 b.2)
      (fun b h m => a.laneCost z limit i b.1 (destination i b h) (decode m))
      (fun b h => r (carry b.1) (destination i b h))
      (fun b m => (a.price j z special head b.1 b.2 m : ℚ) / 2^(352+extra special))
      (fun b _ h hh m hm => a.lane_bound z v up limit i (by rwa [ix]) b h m hh hm)
      (fun b _ h hh => tr _ _ h hh) ?_
    intro b _ m _
    refine ⟨?_,Directed.exact_value ..⟩
    unfold price
    split
    · exact v.charge j z hj _ _ _ _
    · exact Nat.zero_le _
  intro y
  have small (n : ℕ) (hn : n < fromCount z) := rounded_bound up _ _ _ (act n hn).1
  have lim : growth (t+1) < 2^1280 :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have eq : y = rounded up (672+extra special) (digit1280 (F c) 15) := by
    unfold y step
    rw [digit1280_eq,output_eq]
    exact extract_series _ _ _ (fun n hn => (small n hn).trans_lt lim) _ hc
  rw [eq]
  exact ⟨small c hc,(act c hc).2.round⟩

theorem flag_sum (limit : ℕ) (special head : Bool) (i : FirstState)
    (r : StatePrice) (u : Part) (m h : ℕ) :
    (∑ d : Bool, a.laneCost z limit i u (destination i (u,d) h) (decode m) *
      r (carry u) (destination i (u,d) h) *
      ((a.price j z special head u d m : ℚ) / 2^(352+extra special))) =
    ∑ f : Fin 8, if Slots.pass j z (decode m) i (rowIndex h f) then
      a.laneCost z limit i u (rowIndex h f) (decode m) *
        a.paid j z special head u (decode m) * r (carry u) (rowIndex h f)
      else 0 := by
  let D := decode m
  let active := ∀ b : Fin 4, Front.slot z b = j → b ∈ D
  have iff (f : Fin 8) : Slots.pass j z (decode m) i (rowIndex h f) ↔
      active ∧ f = flag i.2 (hit j z D) := pass_iff ..
  simp_rw [iff]
  by_cases ok : active
  · have priceEq (d : Bool) : a.price j z special head u d m =
        if hit j z D = d then a.charge j z special head D u else 0 := by
      unfold price allowed
      exact if_congr (and_iff_right ok) rfl rfl
    simp only [priceEq,ok,true_and,Nat.cast_ite,Nat.cast_zero,ite_div,zero_div,
      mul_ite,mul_zero,sum_ite_eq,sum_ite_eq',mem_univ,if_true]
    unfold destination paid
    dsimp only [D]
    ring
  · have priceEq (d : Bool) : a.price j z special head u d m = 0 :=
      if_neg (fun p => ok p.1)
    simp [priceEq,ok]

def rowPay (limit : ℕ) (special head : Bool) (i h : FirstState)
    (r : StatePrice) (u : Part) (D : Miss) :=
  if Slots.pass j z D i h then a.laneCost z limit i u h D *
    a.paid j z special head u D * r (carry u) h else 0

theorem trim (g : FirstState → ℚ) :
    (∑ h ∈ range (toCount z), ∑ f : Fin 8, g (rowIndex h f)) =
      ∑ h : FirstState, if h.1.val < toCount z then g h else 0 := by
  rw [Fintype.sum_prod_type]
  have hn := (shapes z none).2.2.2.1
  let q := fun h => ∑ f : Fin 8, g (rowIndex h f)
  have eq : (∑ h ∈ range (toCount z), q h) =
      ∑ h ∈ range 34, if h < toCount z then q h else 0 := by
    rw [← sum_filter,show (range 34).filter (· < toCount z) = range (toCount z) by
      ext h; simp only [mem_range,mem_filter];omega]
  conv_rhs at eq => rw [← Fin.sum_univ_eq_sum_range]
  refine eq.trans (sum_congr rfl fun c _ => ?_)
  have e (f : Fin 8) : rowIndex c.val f = (c,f) := by
    simp [rowIndex,Nat.mod_eq_of_lt c.isLt]
  by_cases cut : c.val < toCount z <;> simp [q,e,cut]

theorem armAction_eq (limit : ℕ) (special head : Bool) (i : FirstState) (r : StatePrice) :
    a.armAction j z limit special head i r =
    ∑ h : FirstState, if h.1.val < toCount z then
      ∑ u : Part, ∑ D : Miss, a.rowPay j z limit special head i h r u D else 0 := by
  rw [armAction,Fintype.sum_prod_type,← trim z (fun h =>
    ∑ u : Part, ∑ D : Miss, a.rowPay j z limit special head i h r u D)]
  simp only [sum_mul]
  simp_rw [sum_comm (s := (univ : Finset Bool)) (t := range 16),
    sum_comm (s := (univ : Finset Bool)) (t := range (toCount z)),flag_sum]
  simp_rw [sum_comm (s := range 16) (t := range (toCount z))]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  simp_rw [sum_comm (s := range 16) (t := (univ : Finset (Fin 8)))]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  exact sum_congr rfl fun u _ => (masks_sum (a.rowPay j z limit special head i (rowIndex h f) r u)).symm

end Raw

namespace Raw
variable (a : Raw) (j : ℕ) (z : Fin 11)

theorem force_paid (D : Miss) (s : ℕ) :
    ((a.force j s * a.weight z D : ℕ) : ℚ) / 2^583 =
      a.tariff.initial.force j s * (a.slots j z).weight D := by
  rw [← force_eq,← weight_eq,Nat.cast_mul,div_mul_div_comm,← pow_add]

theorem normal_paid (D : Miss) :
    ((a.normal * a.weight z D : ℕ) : ℚ) / 2^583 =
      a.tariff.initial.normal * (a.slots j z).weight D := by
  rw [← normal_eq,← weight_eq,Nat.cast_mul,div_mul_div_comm,← pow_add]

theorem later_paid (D : Miss) :
    ((2^231 * a.weight z D : ℕ) : ℚ) / 2^583 = (a.slots j z).weight D := by
  rw [← weight_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    show 583 = 231+352 by decide,pow_add,mul_div_mul_left _ _ (by positivity)]

def baseCost (limit : ℕ) (i h : FirstState) (D : Miss) :=
  a.laneCost z limit i (.inr false) h D * (a.slots j z).weight D

def bonus (limit : ℕ) (i h : FirstState) (D : Miss) :=
  let s := a.slots j z
  a.laneCost z limit i (.inl none) h D * s.freeWeight D +
    ∑ b ∈ Tariff.support 1 z, s.force b *
      (cost z (Tariff.support 1 z) (a.tariff.blockPrice z) i h
        (univ.filter (localCap 1 limit z i h)) (some b) D * s.weight D)

theorem sum_mark (limit : ℕ) (head : Bool) (i h : FirstState) (r : StatePrice) (D : Miss)
    (ok : Slots.pass j z D i h) :
    (∑ u : Option (Fin 4), a.rowPay j z limit true head i h r (.inl u) D) =
      a.bonus j z limit i h D * r false h := by
  rw [Fintype.sum_option]
  unfold bonus
  dsimp only
  rw [add_mul,sum_mul]
  apply congrArg₂ (· + · : ℚ → ℚ → ℚ)
  · simp only [rowPay,if_pos ok,paid,charge,if_true,extra,carry]
    rw [show 352+231 = 583 by decide,changed_eq]
  · have eq : Tariff.support 1 z = univ.filter (· ∈ Tariff.support 1 z) := by
      simp
    conv_rhs => arg 1; rw [eq]
    rw [sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b ∈ Tariff.support 1 z
    · simp only [rowPay,if_pos ok,paid,charge,hasSlot,if_pos hb,Option.isSome_some,
        Bool.and_self,if_true,extra,carry,laneCost,book]
      rw [show 352+231 = 583 by decide,force_paid]
      change _ * (a.tariff.initial.force j (Front.slot z b) * _) * _ =
        a.tariff.initial.force j (Front.slot z b) * (_ * _) * _
      ring
    · simp [rowPay,paid,charge,hasSlot,hb]

def combine (special head : Bool) (r : StatePrice) (h : FirstState) (x y : ℚ) :=
  if special then x * r true h + y * r false h +
    (if head then a.tariff.initial.normal * (x * r false h) else 0)
  else x * r false h

theorem sum_rows (limit : ℕ) (special head : Bool) (i h : FirstState)
    (r : StatePrice) (D : Miss) :
    (∑ u : Part, a.rowPay j z limit special head i h r u D) =
      if Slots.pass j z D i h then
        a.combine special head r h (a.baseCost j z limit i h D) (a.bonus j z limit i h D)
      else 0 := by
  by_cases ok : Slots.pass j z D i h
  · rw [if_pos ok,Fintype.sum_sum_type,Fintype.sum_bool]
    cases special
    · have zero (u : Option (Fin 4)) :
          a.rowPay j z limit false head i h r (.inl u) D = 0 := by
        cases u <;> simp [rowPay,paid,charge]
      simp only [zero,sum_const_zero]
      simp only [rowPay,if_pos ok,paid,charge,Bool.false_eq_true,
        if_false,extra,Nat.add_zero,carry,combine,baseCost,Nat.cast_zero,zero_div,
        mul_zero,zero_mul,zero_add]
      rw [weight_eq a j z D]
    · rw [sum_mark a j z limit head i h r D ok]
      have later : a.laneCost z limit i (.inr true) h D =
          a.laneCost z limit i (.inr false) h D := rfl
      cases head <;>
        simp only [rowPay,if_pos ok,paid,charge,Bool.false_eq_true,if_false,if_true,extra,
          show 352+231 = 583 by decide,carry,combine,baseCost,Nat.cast_zero,zero_div,
          mul_zero,zero_mul,later,later_paid a j z D,normal_paid a j z D] <;> ring
  · simp [rowPay,ok]

def capRow (limit : ℕ) (T : Entry) (i h : FirstState) :=
  if h.1.val < toCount z then ∑ m ∈ univ.filter (localCap 1 limit z i h), T.pay i h m else 0

theorem exact_row (limit : ℕ) (special head : Bool) (i h : FirstState) (r : StatePrice) :
    (if h.1.val < toCount z then
      ∑ u : Part, ∑ D : Miss, a.rowPay j z limit special head i h r u D else 0) =
      a.combine special head r h
        (capRow z limit ((a.slots j z).ordinary j z) i h)
        (capRow z limit ((a.slots j z).modified j z) i h) := by
  unfold capRow
  split
  · rw [sum_comm]
    simp_rw [sum_rows]
    have law : (a.slots j z).law = table z (Tariff.support 1 z) (a.tariff.blockPrice z) := rfl
    rw [plain _ _ _ _ _ law,modified _ _ _ _ _ law]
    cases special <;> cases head <;>
      simp only [combine,if_true,Bool.false_eq_true,if_false,add_zero,sum_mul,mul_sum,
        ← sum_add_distrib] <;>
      refine sum_congr rfl fun D _ => ?_
    all_goals by_cases hd : Slots.pass j z D i h <;>
      simp only [hd,if_true,if_false,baseCost,bonus,laneCost,book,zero_mul,mul_zero,add_zero,add_mul,sum_mul]
  · simp [combine]

theorem exact_action (limit : ℕ) (special head : Bool) (i : FirstState) (r : StatePrice) :
    let X := capRow z limit ((a.slots j z).ordinary j z)
    let Y := capRow z limit ((a.slots j z).modified j z)
    a.armAction j z limit special head i r =
      if special then act X (r true) i + act Y (r false) i +
        (if head then a.tariff.initial.normal * act X (r false) i else 0)
      else act X (r false) i := by
  intro X Y
  rw [armAction_eq]
  simp_rw [exact_row]
  cases special <;> cases head <;> simp [X,Y,combine,act,sum_add_distrib,mul_sum]

end Raw

theorem Directed.grid {up : Bool} {x : ℚ} {v : ℕ} (h : Directed up 200 x v) :
    Directed up 200 (fine up x) v := by
  have pos : (0 : ℚ) < 2^200 := by positivity
  have hx : 0 ≤ x := h.1
  have h0 : 0 ≤ x * 2^200 := mul_nonneg hx pos.le
  cases up
  · have hv : (v : ℚ) / 2^200 ≤ x := h.2
    have le : (v : ℤ) ≤ ⌊x * 2^200⌋ := Int.le_floor.mpr (by
      simpa only [Int.cast_natCast] using (div_le_iff₀ pos).mp hv)
    have hn : (0 : ℤ) ≤ ⌊x * 2^200⌋ := (Int.natCast_nonneg _).trans le
    change 0 ≤ (⌊x * 2^200⌋ : ℤ) / (2^200 : ℚ) ∧ (v : ℚ) / 2^200 ≤
      (⌊x * 2^200⌋ : ℤ) / (2^200 : ℚ)
    exact ⟨div_nonneg (by exact_mod_cast hn) pos.le,
      div_le_div_of_nonneg_right (by exact_mod_cast le) pos.le⟩
  · have hv : x ≤ (v : ℚ) / 2^200 := h.2
    have le : ⌈x * 2^200⌉ ≤ (v : ℤ) := Int.ceil_le.mpr (by
      simpa only [Int.cast_natCast] using (le_div_iff₀ pos).mp hv)
    have hn := h0.trans (Int.le_ceil (x * 2^200))
    change 0 ≤ (⌈x * 2^200⌉ : ℤ) / (2^200 : ℚ) ∧
      (⌈x * 2^200⌉ : ℤ) / (2^200 : ℚ) ≤ (v : ℚ) / 2^200
    exact ⟨div_nonneg hn pos.le,div_le_div_of_nonneg_right (by exact_mod_cast le) pos.le⟩

theorem fine_zero (b : Bool) : fine b 0 = 0 := by cases b <;> simp [fine]

def boundarySize (t : ℕ) := if t = 11 then 34 else if t = 10 then 19 else 13

theorem previous_sizes (t : ℕ) (ht : t ≤ 10) :
    toCount (previous t) = boundarySize t ∧ fromCount (previous t) = boundarySize (t+1) := by
  unfold previous boundarySize toCount fromCount
  simp only [Nat.mod_eq_of_lt (show 10-t < 11 by omega)]
  split_ifs <;> omega

theorem initial_total : ∑ c ∈ range 34, initialWeight c = 32^29 := by
  have h := add_pow (1 : ℕ) 31 29
  rw [show (1 : ℕ) + 31 = 32 by rfl] at h
  rw [h]
  calc
    _ = ∑ c ∈ range (29+1), initialWeight c := by
      symm
      refine sum_subset (range_mono (by decide)) ?_
      intro i _ hi
      rw [mem_range] at hi
      simp [initialWeight,Nat.choose_eq_zero_of_lt (show 29 < i by omega)]
    _ = _ := by
      apply sum_congr rfl
      intro i _
      simp [initialWeight,mul_comm]

namespace Raw
open UnionLaw.Certified
variable (a : Raw) (j : ℕ)

def finalPrice (up : Bool) : StatePrice := fun b i =>
  if b then 0 else fine up ((a.tariff.rates 1).guard (decide (4 ≤ i.2.val)) i.1)

theorem terminal_bound (up : Bool) (h r : ℕ) (hh : h < 13) :
    Directed up 200 (UnionLaw.guardPrice UnionLaw.guardCounts h r)
      (UnionLaw.Certified.terminal up.toNat h r) := by
  refine ⟨UnionLaw.guardPrice0 _ h r,?_⟩
  cases up
  · exact terminal_left h r hh
  · exact terminal_right h r hh

theorem end_digit (up : Bool) (h r : ℕ) (hh : h < 13) :
    digit1280 (series 13 (2^1280) (fun i => UnionLaw.Certified.terminal up.toNat i r)) h =
      UnionLaw.Certified.terminal up.toNat h r := by
  rw [digit1280_eq]
  apply extract_series _ _ _ _ _ hh
  intro i _
  exact lt_of_le_of_lt (terminal_cap up.toNat i r (by cases up <;> decide))
    (show 2^200 < (2:ℕ)^1280 by decide)

theorem end_price (up : Bool) (f : Fin 8) (h : ℕ) (hh : h < 13) :
    a.finalPrice up false (rowIndex h f) =
      fine up (UnionLaw.guardPrice UnionLaw.guardCounts h (a.guard (decide (4 ≤ f.val)))) := by
  have lt : h < 34 := by omega
  simp only [finalPrice,Bool.false_eq_true,if_false,Tariff.rates,tariff,
    UnionLaw.Certified.tariff,rowIndex,Nat.mod_eq_of_lt lt]

theorem pair_terminal (up : Bool) (h r d : ℕ) (x : ℚ) (hh : h < 13)
    (hd : d = UnionLaw.Certified.terminal up.toNat h r)
    (hx : x = fine up (UnionLaw.guardPrice UnionLaw.guardCounts h r)) :
    d ≤ growth 0 ∧ Directed up 200 x d := by
  subst d
  subst x
  exact ⟨terminal_cap up.toNat h r (by cases up <;> decide),(terminal_bound up h r hh).grid⟩

theorem ending_tracks (up : Bool) : Tracks up 0 (boundarySize 0) (a.ending up) (a.finalPrice up) := by
  intro b f h hh
  change h < 13 at hh
  cases b
  · let r := a.guard (decide (4 ≤ f.val))
    exact pair_terminal up h r (digit1280 (a.ending up false f) h)
      (a.finalPrice up false (rowIndex h f)) hh (end_digit up h r hh) (a.end_price up f h hh)
  · change digit1280 0 h ≤ growth 0 ∧ Directed up 200 0 (digit1280 0 h)
    rw [digit1280_eq,Nat.zero_div,Nat.zero_mod]
    exact ⟨Nat.zero_le _,Directed.zero up 200⟩

def update (up : Bool) (limit : ℕ) (z : Fin 11) (V : PackedState) : PackedState :=
  let start := (j+1)/4
  fun b f =>
    if b then
      if start < z.val then a.step j z up limit true false V f else 0
    else
      if z.val = start then a.step j z up limit true true V f
      else a.step j z up limit false false V f

def gridUpdate (up : Bool) (limit : ℕ) (z : Fin 11) (r : StatePrice) : StatePrice :=
  let start := (j+1)/4
  fun b i =>
    if b then
      if start < z.val then fine up (a.armAction j z limit true false i r) else 0
    else
      if z.val = start then fine up (a.armAction j z limit true true i r)
      else fine up (a.armAction j z limit false false i r)

def backward (up : Bool) (limit : ℕ) : ℕ → PackedState
  | 0 => a.ending up
  | t+1 => a.update j up limit (previous t) (backward up limit t)

def gridBack (up : Bool) (limit : ℕ) : ℕ → StatePrice
  | 0 => a.finalPrice up
  | t+1 => a.gridUpdate j up limit (previous t) (gridBack up limit t)

theorem tracks (v : a.Valid) (hj : j ≤ 35) (up : Bool) (limit t : ℕ) (ht : t ≤ 11) :
    Tracks up t (boundarySize t) (a.backward j up limit t) (a.gridBack j up limit t) := by
  induction t with
  | zero => exact a.ending_tracks up
  | succ t ih =>
    have ht' : t ≤ 10 := by omega
    obtain ⟨left,right⟩ := previous_sizes t ht'
    have tr := ih (by omega)
    rw [← left] at tr
    intro b f h hh
    rw [← right] at hh
    have step' (s k : Bool) :
        let y := digit1280 (a.step j (previous t) up limit s k (a.backward j up limit t) f) h
        y ≤ growth (t+1) ∧ Directed up 200
          (fine up (a.armAction j (previous t) limit s k (rowIndex h f) (a.gridBack j up limit t))) y := by
      have e := a.step_bounds j (previous t) v hj up limit s k t ht' _ _ tr f h hh
      exact ⟨e.1,e.2.grid⟩
    cases b
    · by_cases he : (previous t).val = (j+1)/4
      · simpa only [backward,gridBack,update,gridUpdate,Bool.false_eq_true,if_false,he,if_true]
          using step' true true
      · simpa only [backward,gridBack,update,gridUpdate,Bool.false_eq_true,if_false,he]
          using step' false false
    · by_cases he : (j+1)/4 < (previous t).val
      · simpa only [backward,gridBack,update,gridUpdate,if_true,he] using step' true false
      · simp only [backward,gridBack,update,gridUpdate,if_true,he,if_false,
          digit1280_eq,Nat.zero_div,Nat.zero_mod]
        exact ⟨Nat.zero_le _,Directed.zero ..⟩

def quote (up : Bool) (limit : ℕ) :=
  let V := a.backward j up limit 11 false 0
  digit1280 (series 34 (2^1280) (digit1280 V) * revPack initialWeight 34) 33

theorem quote_eq (v : a.Valid) (hj : j ≤ 35) (up : Bool) (limit : ℕ) :
    let V := a.backward j up limit 11 false 0
    a.quote j up limit = ∑ c ∈ range 34, digit1280 V c * initialWeight c := by
  intro V
  have tr := a.tracks j v hj up limit 11 le_rfl false 0
  unfold quote
  rw [revPack_eq]
  exact initial_digit _ _ (fun c hc => (tr c hc).1) initial_total

end Raw

def liftState (r : StatePrice) (b : Bool) (i : FirstState) := r (!b) i

def folded (up : Bool) (g : FirstState → ℚ) (mass : ℚ) (stop : ℕ) :
    List (Marked FirstState) → StatePrice
  | [] => fun b i => if b then 0 else fine up (g i)
  | L :: ls =>
    let r := folded up g mass stop ls
    let X := matrix L.plain up
    let Y := matrix L.special up
    fun b i =>
      if b then
        if ls.length < stop then fine up (act X (r true) i + act Y (r false) i) else 0
      else
        if ls.length = stop then fine up (act X (r true) i + act Y (r false) i +
          mass * act X (r false) i)
        else fine up (act X (r false) i)

theorem flag_act (up : Bool) (L : Marked FirstState)
    (r : Bool × FirstState → ℚ) (b : Bool) (i : FirstState) :
    act (matrix (flagged L) up) r (b,i) =
      if b then act (matrix L.plain up) (fun h => r (true,h)) i
      else act (matrix L.plain up) (fun h => r (false,h)) i +
        act (matrix L.special up) (fun h => r (true,h)) i := by
  rw [act,Fintype.sum_prod_type,Fintype.sum_bool]
  cases up <;> cases b <;>
    simp [act,matrix,flagged,liftEntry,add_comm]

theorem tail_fold (up : Bool) (g : FirstState → ℚ) (mass : ℚ) (stop : ℕ)
    (ls : List (Marked FirstState)) (small : ls.length ≤ stop) (b : Bool) (i : FirstState) :
    folded up g mass stop ls b i =
      refinedValue up (finishMarked g) (ls.map flagged) (!b,i) := by
  induction ls generalizing i b with
  | nil => cases b <;> simp [folded,refinedValue,finishMarked,fine_zero]
  | cons L ls ih =>
    rw [List.length_cons] at small
    have lt : ls.length < stop := small
    have e (d : Bool) : folded up g mass stop ls d =
        fun h => refinedValue up (finishMarked g) (ls.map flagged) (!d,h) :=
      funext fun h => ih lt.le d h
    cases b <;> simp [folded,lt,lt.ne,e,refinedValue,flag_act]

theorem mix_act (up : Bool) (L : Marked FirstState) (n : ℚ) (hn : 0 ≤ n)
    (g : FirstState → ℚ) (i : FirstState) :
    act (matrix (injectNormal L n hn).special up) g i =
      act (matrix L.special up) g i + n * act (matrix L.plain up) g i := by
  unfold act
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  cases up <;> simp [matrix,injectNormal,mixLayer] <;> ring

theorem prefix_fold (up : Bool) (g : FirstState → ℚ) (n : ℚ) (hn : 0 ≤ n)
    (pre : List (Layer FirstState)) (L : Marked FirstState) (tail : List (Marked FirstState))
    (i : FirstState) :
    folded up g n tail.length (pack pre L tail) false i =
      roundPrefix up g pre L tail n hn i := by
  induction pre generalizing i with
  | nil =>
    have e (b : Bool) : folded up g n tail.length tail b =
        fun h => refinedValue up (finishMarked g) (tail.map flagged) (!b,h) :=
      funext fun h => tail_fold up g n tail.length tail le_rfl b h
    simp only [pack,List.map_nil,List.nil_append,folded,Bool.false_eq_true,if_false,
      if_true,e,roundPrefix,frontValue,List.map_cons,refinedValue,flag_act]
    rw [mix_act]
    simp [injectNormal,add_assoc]
  | cons A pre ih =>
    have ne : (pack pre L tail).length ≠ tail.length := by simp [pack]; omega
    have eq : pack (A :: pre) L tail = unmarked A :: pack pre L tail := rfl
    rw [eq,folded]
    change (if (pack pre L tail).length = tail.length then _ else _) = _
    rw [if_neg ne]
    change fine up (act (matrix A up) (folded up g n tail.length (pack pre L tail) false) i) =
      fine up (act (matrix A up) (roundPrefix up g pre L tail n hn) i)
    rw [show folded up g n tail.length (pack pre L tail) false =
      roundPrefix up g pre L tail n hn from funext ih]

namespace Raw
variable (a : Raw) (j : ℕ)

def lastCost (i : FirstState) := (a.tariff.rates 1).guard (decide (4 ≤ i.2.val)) i.1

def represents (up : Bool) (limit : ℕ) (B : Fin 11 → Marked FirstState) :=
  ∀ z, matrix (B z).plain up = capRow z limit ((a.slots j z).ordinary j z) ∧
    matrix (B z).special up = capRow z limit ((a.slots j z).modified j z)

theorem gridBack_fold (hj : j ≤ 35) (up : Bool) (limit : ℕ)
    (B : Fin 11 → Marked FirstState) (ok : a.represents j up limit B)
    (t : ℕ) (ht : t ≤ 11) :
    a.gridBack j up limit t =
      folded up a.lastCost a.tariff.initial.normal (10-(j+1)/4)
        ((List.ofFn B).drop (11-t)) := by
  have len : (List.ofFn B).length = 11 := by simp
  induction t with
  | zero =>
    rw [gridBack, Nat.sub_zero, List.drop_eq_nil_of_le (by omega),folded]
    rfl
  | succ t ih =>
    have lt : 11 - (t+1) < (List.ofFn B).length := by omega
    have eq : (List.ofFn B)[11-(t+1)] = B (previous t) := by
      rw [List.getElem_ofFn]
      apply congrArg B
      ext
      simp only [previous,Nat.mod_eq_of_lt (show 10-t < 11 by omega)]
      omega
    have size : ((List.ofFn B).drop (11-t)).length = t := by rw [List.length_drop,len];omega
    rw [gridBack,ih (by omega),List.drop_eq_getElem_cons lt,eq,
      show 11-(t+1)+1 = 11-t by omega,folded]
    obtain ⟨x,y⟩ := ok (previous t)
    have ix : (previous t).val = 10-t := Nat.mod_eq_of_lt (by omega)
    have head : (previous t).val = (j+1)/4 ↔ t = 10-(j+1)/4 := by omega
    have late : (j+1)/4 < (previous t).val ↔ t < 10-(j+1)/4 := by omega
    funext b i
    cases b <;> simp only [gridUpdate,size,x,y,late,head,exact_action,
      Bool.false_eq_true,if_false,if_true,add_zero]

theorem gridBack_prefix (hj : j ≤ 35) (up : Bool) (limit : ℕ)
    (B : Fin 11 → Marked FirstState) (ok : a.represents j up limit B)
    (s : FirstRow j) (layers : List.ofFn B = pack s.pre s.head s.tail)
    (g : s.terminal = a.lastCost) (n : s.normal = a.tariff.initial.normal) :
    a.gridBack j up limit 11 false =
      roundPrefix up s.terminal s.pre s.head s.tail s.normal s.normal_nonneg := by
  have e : 10-(j+1)/4 = s.tail.length := by
    have := s.splitAt
    have := s.blocks
    omega
  rw [gridBack_fold a j hj up limit B ok _ le_rfl,Nat.sub_self,List.drop_zero,layers,
    e,← g,← n]
  exact funext fun i => prefix_fold ..

def average (f : FirstState → ℚ) := ∑ i, firstMass 1 29 i * f i

theorem average_eq (f : FirstState → ℚ) :
    average f = ∑ c ∈ range 34, f (rowIndex c 0) * ((initialWeight c : ℚ) / 2^145) := by
  rw [average,Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · have eq : rowIndex c.val 0 = (c,0) := by simp [rowIndex,Nat.mod_eq_of_lt c.isLt]
    rw [eq,mul_comm,firstMass]
    have power : (((16 * 2^(1 : Fin 3).val : ℕ)^29 : ℕ) : ℚ) = 2^145 := by
      rw [show (16 * 2^(1 : Fin 3).val : ℕ)^29 = 2^145 by decide]
      push_cast
      rfl
    simp only [if_true,power]
    rfl
  · intro u _ hu
    simp [firstMass,hu]

theorem quote_bound (v : a.Valid) (hj : j ≤ 35) (up : Bool) (limit : ℕ) :
    Directed up 345 (average (a.gridBack j up limit 11 false)) (a.quote j up limit) := by
  rw [average_eq,quote_eq a j v hj]
  exact Directed.sum _ _ _ fun c hc =>
    (a.tracks j v hj up limit 11 le_rfl false 0 c (mem_range.mp hc)).2.mul
      (Directed.exact_value up 145 (initialWeight c))

theorem bracket (v : a.Valid) (hj : j ≤ 35) (e p : ℕ)
    (B : Fin 11 → Marked FirstState) (upper : a.represents j true e B)
    (lower : a.represents j false p B)
    (s : FirstRow j) (layers : List.ofFn B = pack s.pre s.head s.tail)
    (g : s.terminal = a.lastCost) (n : s.normal = a.tariff.initial.normal)
    (delta : ℕ) (ok : a.quote j true e ≤ delta + if e = 1 then 0 else a.quote j false p) :
    s.directedCost 1 29 e ≤ (delta : ℚ) / 2^345 := by
  have h := (a.quote_bound j v hj true e).2
  have l := (a.quote_bound j v hj false p).2
  rw [gridBack_prefix a j hj true e B upper s layers g n] at h
  rw [gridBack_prefix a j hj false p B lower s layers g n] at l
  simp only [if_true,Bool.false_eq_true,if_false] at h l
  unfold FirstRow.directedCost
  by_cases he : e = 1
  · simp only [if_pos he,sub_zero]
    simp only [if_pos he,add_zero] at ok
    exact h.trans (div_le_div_of_nonneg_right (by exact_mod_cast ok) (by positivity))
  · simp only [if_neg he,mul_sub,sum_sub_distrib]
    simp only [if_neg he] at ok
    have rate : (a.quote j true e : ℚ) / 2^345 ≤
        (delta : ℚ) / 2^345 + (a.quote j false p : ℚ) / 2^345 := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast ok) (by positivity)
    exact sub_le_iff_le_add.mpr (h.trans (rate.trans (add_le_add le_rfl l)))

end Raw

namespace Raw

theorem canonical_eq (V : PackedState) : canonical V = V := by
  funext b f
  cases b <;> fin_cases f <;> rfl

theorem withBox_eq (z : Fin 11) (f : Option (Fin 4)) (F : LawBox → ℕ) :
    withBox z f F = F (selectBox z f) := by
  cases f <;> simp only [withBox,selectBox] <;> split_ifs <;> rfl

theorem withGroup_eq (f : Fin 8) (F : Fin 4 → ℕ) : withGroup f F = F (Tariff.group f) := by
  fin_cases f <;> rfl

theorem quickDot_eq (L : ℕ → ℕ → ℕ) (V c h : ℕ) : quickDot L V c h = dot L V c h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [quickDot,dot,ih,← digit1280_eq]
    split
    · next hx => rw [hx,mul_zero]
    · rfl

section
variable (a : Raw) (j : ℕ) (z : Fin 11)

theorem sharedPiece_eq (up : Bool) (limit : ℕ) (special head : Bool) (f : Fin 8)
    (V : PackedState) (c : ℕ) (u : Part) (d : Bool) :
    a.sharedPiece j z up limit special head f V c u d =
      a.piece j z up limit special head f V c u d := by
  simp only [sharedPiece,withGroup_eq,withBox_eq,quickDot_eq,piece]

theorem sharedAction_eq (up : Bool) (limit : ℕ) (special head : Bool) (f : Fin 8) (V : PackedState) :
    a.sharedAction j z up limit special head f V = a.action j z up limit special head f V := by
  funext c
  simp only [sharedAction,sharedPiece_eq,action]

theorem sharedUpdate_eq (up : Bool) (limit : ℕ) (V : PackedState) :
    a.sharedUpdate j up limit z V = a.update j up limit z V := by
  simp only [sharedUpdate,sharedStep,sharedAction_eq,update,step]

end

theorem sharedBack_eq (a : Raw) (j : ℕ) (up : Bool) (limit t : ℕ) :
    sharedBack a j up limit t = a.backward j up limit t := by
  induction t with
  | zero => rw [sharedBack,canonical_eq,backward]
  | succ t ih => rw [sharedBack,canonical_eq,ih,sharedUpdate_eq,backward]

theorem sharedQuote_eq (a : Raw) (j : ℕ) (up : Bool) (limit : ℕ) :
    a.sharedQuote j up limit = a.quote j up limit := by
  unfold sharedQuote quote
  rw [sharedBack_eq]

end Raw
end
#print axioms Raw.sharedQuote_eq
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed
