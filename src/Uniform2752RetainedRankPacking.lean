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
def data0_0 : ℕ := 0xff0000007f807f803fc0bf401fe0df200ff0ef10ff
def indices0_0 : ℕ := 0x0
theorem valid0_0 : checkProfile 0 ∅ 1 data0_0 indices0_0 = true := by
  decide +kernel

def data0_1 : ℕ := 0xff0000007f807f803fc0bf401fe0df200f306a500c0ff0000007f807f803fc0bf401fe0df200e5064300e0ff0000007f807f803fc0bf401fe0df200d605da00f0ff0000007f807f803fc0bf401fe0df200c4055c0120ff0000007f807f803fc0bf401fe0df200ab04ad0190ff0000007f807f803fc0bf401fe0df2008803b80230ff0000007f807f803fc0bf401fe0df2005702610310ff0000007f807f803fc0bf401fe0df200000000057
def indices0_1 : ℕ := 0x7007007007007007007007007007007007006006006006006006006006006006006006006006005005005005005005005005005005005005005005005004004004004004004004004004004004004004004004004004004003003003003003003003003003003003003003003003003003003003003003003003003003002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem valid0_1 : checkProfile 0 {0} 8 data0_1 indices0_1 = true := by
  decide +kernel

def data0_2 : ℕ := 0xff0000007f807f803fc0bf401e605b200f30ad100c0ff0000007f807f803fc0bf401cc056400e60aaa00d0ff0000007f807f803fc0bf401ae050a00d70a7d00f0ff0000007f807f803fc0bf40188049800c40a440130ff0000007f807f803fc0bf40156040200ab09f90190ff0000007f807f803fc0bf401100330008809900230ff0000007f807f803fc0bf400ae020a005708fd0310ff0000007f807f803fc0bf400000000000007f8057
def indices0_2 : ℕ := 0x1001001001000000000000000000000000002002001001001001000000000000000000000000003002002002001001001001001000000000000000000004003003003002002002002001001001001000000000000000000005005004004004003003003003002002002001001001001000000000000000000000000000006006005005005004004004004003003003003002002002002001001001001000000000000000000000000000000000000000000007007007007006006006006005005005005004004004004003003003003002002002002002001001001001001001000000000000000000000000000000000000000000000000000000007007007007007007007007006006006006006006006005005005005005005004004004004004004004003003003003003003003003003002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000
theorem valid0_2 : checkProfile 0 {1} 8 data0_2 indices0_2 = true := by
  decide +kernel

def data0_3 : ℕ := 0xff0000007f807f803fc0bf400ae020a004f00ed0040ff0000007f807f803fc0bf401100330007001500020ff0000007f807f803fc0bf400ae020a004700d50040ff0000007f807f803fc0bf401560402008301890010ff0000007f807f803fc0bf4011003300065012f0030ff0000007f807f803fc0bf400ae020a004100c30050ff0000007f807f803fc0bf401880498008a019e0010ff0000007f807f803fc0bf4015604020075015f0030ff0000007f807f803fc0bf401100330005b01110040ff0000007f807f803fc0bf400ae020a003b00b10040ff0000007f807f803fc0bf401ae050a0085018f0020ff0000007f807f803fc0bf401880498007601620030ff0000007f807f803fc0bf4015604020065012f0040ff0000007f807f803fc0bf401100330004e00ea0030ff0000007f807f803fc0bf400ae020a003200960040ff0000007f807f803fc0bf401cc0564007101530020ff0000007f807f803fc0bf401ae050a006701350030ff0000007f807f803fc0bf401880498005c01140040ff0000007f807f803fc0bf401560402004f00ed0040ff0000007f807f803fc0bf401100330003c00b40040ff0000007f807f803fc0bf400ae020a0024006c0040ff0000007f807f803fc0bf401e605b2004f00ed0040ff0000007f807f803fc0bf401cc0564004800d80040ff0000007f807f803fc0bf401ae050a004200c60040ff0000007f807f803fc0bf401880498003b00b10040ff0000007f807f803fc0bf401560402003200960040ff0000007f807f803fc0bf4011003300024006c0050ff0000007f807f803fc0bf400ae020a001200360060ff0000007f807f803fc0bf401e605b2000000000080ff0000007f807f803fc0bf401cc0564000000000070ff0000007f807f803fc0bf401ae050a000000000060ff0000007f807f803fc0bf401880498000000000070ff0000007f807f803fc0bf401560402000000000090ff0000007f807f803fc0bf4011003300000000000e0ff0000007f807f803fc0bf400ae020a000000000120ff0000007f807f803fc0bf40000000000000000057
def indices0_3 : ℕ := 0x2302302302300000000000000000000000002202202102102102100000000000000000000000002001f01f01f01e01e01e01e01e00000000000000000001d01c01c01c01b01b01b01b01a01a01a01a00000000000000000001901901801801801701701701701601601601501501501500000000000000000000000000001401401301301301201201201201101101101101001001001000f00f00f00f00000000000000000000000000000000000000000000e00e00e00e00d00d00d00d00c00c00c00c00b00b00b00b00a00a00a00a009009009009009008008008008008008000000000000000000000000000000000000000000000000000000007007007007007007007007006006006006006006006005005005005005005004004004004004004004003003003003003003003003003002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000
theorem valid0_3 : checkProfile 0 {0,1} 36 data0_3 indices0_3 = true := by
  decide +kernel

def data0_4 : ℕ := 0xff0000007f807f800000000000007f800000bf40540ff0000007f807f803cc03cc01e609de00f30ce700c0ff0000007f807f80398039801cc09c400e60cda00d0ff0000007f807f80358035801ac09a400d60cca0100ff0000007f807f8030c030c0186097e00c30cb70130ff0000007f807f802a402a40152094a00a90c9d01a0ff0000007f807f802140214010a090200850c790240ff0000007f807f80150015000a808a000540c48031
def indices0_4 : ℕ := 0x7007007007000000000000007007007007007007000000007007001001001000000000007007007000000007001001000007007002002001000000007007000007007001001007007002002001007003002001001000007007007000007007001001007007002007007003000007007004003003002002001001000007007007000007007001001007007002002007007003003007007004004007007005005004004003003002002001001000000007007007007007007000000007007001001000007002002000007003003000007004004000007007005005004007007007006006006006005005004004003002002001000000007007007007000000000000007007007007001001001000000007007002001001000000007003002002001001000007004003003002002001000000007005005005004004003003002002001000000007007006006006006005005004003003002001001000000007007007007006006006006005005004004003002002001001001000000000000
theorem valid0_4 : checkProfile 0 {2} 8 data0_4 indices0_4 = true := by
  decide +kernel

def data0_5 : ℕ := 0xff0000007f807f80150015000a808a0004c04180040ff0000007f807f800000000000007f8000003cc0080ff0000007f807f802140214010a0902006e04020030ff0000007f807f80150015000a808a0004603da0050ff0000007f807f800000000000007f8000003940060ff0000007f807f802a402a40152094a008203da0020ff0000007f807f802140214010a0902006403bc0030ff0000007f807f80150015000a808a0004103990050ff0000007f807f800000000000007f8000003580050ff0000007f807f8030c030c0186097e008903990010ff0000007f807f802a402a40152094a007403840030ff0000007f807f802140214010a0902005b036b0050ff0000007f807f80150015000a808a0003a034a0020ff0000007f807f800000000000007f8000003100070ff0000007f807f80358035801ac09a40083032f0010ff0000007f807f8030c030c0186097e007403200030ff0000007f807f802a402a40152094a0062030e0030ff0000007f807f802140214010a0902004d02f90040ff0000007f807f80150015000a808a0002f02db0030ff0000007f807f800000000000007f8000002ac00b0ff0000007f807f80398039801cc09c4007102910020ff0000007f807f80358035801ac09a4006602860040ff0000007f807f8030c030c0186097e005b027b0040ff0000007f807f802a402a40152094a004d026d0040ff0000007f807f802140214010a0902003c025c0040ff0000007f807f80150015000a808a0002102410030ff0000007f807f800000000000007f80000022000e0ff0000007f807f803cc03cc01e609de004f01ab0040ff0000007f807f80398039801cc09c4004801a40040ff0000007f807f80358035801ac09a40042019e0050ff0000007f807f8030c030c0186097e003a01960030ff0000007f807f802a402a40152094a0030018c0040ff0000007f807f802140214010a09020022017e0030ff0000007f807f80150015000a808a0000f016b0080ff0000007f807f800000000000007f80000015c0120ff0000007f807f800000000000007f80000000000f0ff0000007f807f803cc03cc01e609de000000000080ff0000007f807f80398039801cc09c4000000000070ff0000007f807f80358035801ac09a4000000000060ff0000007f807f8030c030c0186097e000000000080ff0000007f807f802a402a40152094a0000000000a0ff0000007f807f802140214010a09020000000000e0ff0000007f807f80150015000a808a000000000013
def indices0_5 : ℕ := 0x2902902902902a02a02a02a02902902902902602602702702602602802802802702702702602602202302302202402402302202202502502402302302201d01e01d01d01f01f01d01d02002001f01d02102001f01f01e01d01701701801701701901901701701a01701701b01801701701c01b01b01a01a01901901801701001001101001001201201001001301301001001401401001001501501001001601601501501401401301301201201101101001000800800800800900900800800a00a00900800b00b00900800c00c00900800d00d00900800800e00e00d00800800800f00f00f00f00e00e00d00d00c00b00b00a009009008008008008000000000000007007007007001001001000000007007002001001000000007003002002001001000007004003003002002001000000007005005005004004003003002002001000000007007006006006006005005004003003002001001000000007007007007006006006006005005004004003002002001001001000000000000
theorem valid0_5 : checkProfile 0 {0,2} 43 data0_5 indices0_5 = true := by
  decide +kernel

def data0_6 : ℕ := 0xff0000007f807f80150015000980098004c08440040ff0000007f807f80214021400de00de006f08670030ff0000007f807f801500150008c008c0046083e0040ff0000007f807f802a402a4010401040082087a0010ff0000007f807f80214021400ca00ca0065085d0040ff0000007f807f80150015000800080004008380040ff0000007f807f8030c030c01120112008908810010ff0000007f807f802a402a400e800e80074086c0040ff0000007f807f80214021400b600b6005b08530040ff0000007f807f80150015000720072003908310030ff0000007f807f803580358010601060083087b0010ff0000007f807f8030c030c00ea00ea0075086d0040ff0000007f807f802a402a400c800c80064085c0040ff0000007f807f802140214009c009c004e08460030ff0000007f807f80150015000600060003008280040ff0000007f807f80398039800e400e40072086a0030ff0000007f807f80358035800ce00ce0067085f0040ff0000007f807f8030c030c00ba00ba005d08550040ff0000007f807f802a402a4009e009e004f08470030ff0000007f807f80214021400780078003c08340030ff0000007f807f801500150004600460023081b0050ff0000007f807f803cc03cc009e009e004f08470040ff0000007f807f80398039800920092004908410040ff0000007f807f803580358008400840042083a0040ff0000007f807f8030c030c00760076003b08330030ff0000007f807f802a402a400600060003008280030ff0000007f807f802140214004400440022081a0050ff0000007f807f801500150001e001e000f08070060ff0000007f807f80000000000000000000007f80540ff0000007f807f803cc03cc00000000000007f80080ff0000007f807f80398039800000000000007f80060ff0000007f807f80358035800000000000007f80070ff0000007f807f8030c030c00000000000007f80070ff0000007f807f802a402a400000000000007f800b0ff0000007f807f80214021400000000000007f800e0ff0000007f807f80150015000000000000007f8013
def indices0_6 : ℕ := 0x700700700700000000000000700700700700700700800800700700100100100000000000700700700f00f00700900900800700700200200100000000700701500700701001000700700a00a00900700300200100100000700700701a00700701601600700701100700700b00800700700400300300200200100100000700700701e00700701b01b00700701701700700701201200700700c00c00700700500500400400300300200200100100000000700700700700700702102100700701f01f01e00701c01c01a00701801801500701301300f00700700d00d00c00700700700600600600600500500400400300200200100000000700700700702302302302300700700700702202202202102100700702001f01f01e01e00701d01c01c01b01b01a00701901801801701701601501500701401401401301301201201101101000f00f00700700e00e00e00e00d00d00c00b00b00a009009008008007007007007006006006006005005004004003002002001001001000000000000
theorem valid0_6 : checkProfile 0 {1,2} 36 data0_6 indices0_6 = true := by
  decide +kernel

def data0_7 : ℕ := 0xff0000007f807f801500150001e001e000900090020ff0000007f807f80150015000460046001400140020ff0000007f807f80214021400440044001200120020ff0000007f807f801500150001e001e000800080010ff0000007f807f80150015000600060001a001a0010ff0000007f807f80214021400780078001e001e0020ff0000007f807f802a402a400600060001800180020ff0000007f807f80214021400440044001000100010ff0000007f807f80150015000720072001900190010ff0000007f807f802140214009c009c002200220020ff0000007f807f802a402a4009e009e002100210010ff0000007f807f8030c030c00760076001a001a0010ff0000007f807f801500150001e001e000600060010ff0000007f807f80150015000800080001300130010ff0000007f807f80214021400b600b6001f001f0020ff0000007f807f802a402a400c800c8002100210020ff0000007f807f8030c030c00ba00ba001e001e0020ff0000007f807f80358035800840084001400140020ff0000007f807f801500150008c008c000900090020ff0000007f807f80214021400ca00ca001300130020ff0000007f807f80150015000800080000800080010ff0000007f807f802a402a400e800e8001800180020ff0000007f807f80150015000720072000700070010ff0000007f807f8030c030c00ea00ea001900190020ff0000007f807f80150015000600060000600060010ff0000007f807f80358035800ce00ce001500150020ff0000007f807f80150015000460046000400040010ff0000007f807f80398039800920092000c000c0020ff0000007f807f80358035800840084000a000a0010ff0000007f807f80150015000980098000000000040ff0000007f807f80214021400de00de000000000030ff0000007f807f801500150008c008c000000000020ff0000007f807f802a402a401040104000000000010ff0000007f807f80214021400ca00ca000000000020ff0000007f807f80150015000800080000000000020ff0000007f807f8030c030c01120112000000000010ff0000007f807f802a402a400e800e8000000000020ff0000007f807f80214021400b600b6000000000020ff0000007f807f80150015000720072000000000010ff0000007f807f80358035801060106000000000010ff0000007f807f8030c030c00ea00ea000000000020ff0000007f807f802a402a400c800c8000000000020ff0000007f807f802140214009c009c000000000010ff0000007f807f80150015000600060000000000020ff0000007f807f80398039800e400e4000000000030ff0000007f807f80358035800ce00ce000000000020ff0000007f807f8030c030c00ba00ba000000000020ff0000007f807f802a402a4009e009e000000000020ff0000007f807f80214021400780078000000000010ff0000007f807f80150015000460046000000000020ff0000007f807f803cc03cc009e009e000000000040ff0000007f807f80398039800920092000000000020ff0000007f807f80358035800840084000000000010ff0000007f807f8030c030c00760076000000000020ff0000007f807f802a402a400600060000000000010ff0000007f807f80214021400440044000000000020ff0000007f807f801500150001e001e000000000020ff0000007f807f80000000000000000000000000540ff0000007f807f803cc03cc00000000000000000080ff0000007f807f80398039800000000000000000060ff0000007f807f80358035800000000000000000070ff0000007f807f8030c030c00000000000000000070ff0000007f807f802a402a4000000000000000000b0ff0000007f807f802140214000000000000000000e0ff0000007f807f8015001500000000000000000013
def indices0_7 : ℕ := 0x700700700700000000000000700700700700700704004000700700100100100000000000700700703f03f00703e03e03d00700700200200100000000700703c00700703b03b00700703a03a03900700300200100100000700700703800700703703700700703600700703503400700700400300300200200100100000700700703300700703203200700703103100700703003000700702f02f00700700500500400400300300200200100100000000700700700700700702e02e00700702d02d02c00702b02b02a00702902902800702702702600700702502502400700700700600600600600500500400400300200200100000000700700700702302302302300700700700702202202202102100700702001f01f01e01e00701d01c01c01b01b01a00701901801801701701601501500701401401401301301201201101101000f00f00700700e00e00e00e00d00d00c00b00b00a009009008008007007007007006006006006005005004004003002002001001001000000000000
theorem valid0_7 : checkProfile 0 {0,1,2} 65 data0_7 indices0_7 = true := by
  decide +kernel

def data0_8 : ℕ := 0xff0000000000000000007f800000bf400000df20570ff0000002b80000015c07f800ae0bf400570df20320ff0000004480000022407f801120bf400890df20230ff000000560000002b007f801580bf400ac0df20180ff0000006200000031007f801880bf400c40df20120ff0000006b00000035807f801ac0bf400d60df200f0ff0000007280000039407f801ca0bf400e50df200e0ff000000798000003cc07f801e60bf400f30df200c
def indices0_8 : ℕ := 0x7007007007007007007007006006006006007007007007006006007007007006006006005005007007007006007007006005005007007006005005004007007006006007007005005007007006004007006005005004003007007007006006007007005005007004004007004003003007006006005005004004003002007007007006006007007005005007007004004007007003003007007002002007007006006005005004004003003002002001001007007007007007007006006007007006005007007005004007007004003007007003002002007007006001001001007007007007006006005005004003003002001001000000000000007007007007006006006006007007007006006005005007006006005005004007006006005005004003007006006005005004003003002007007007006006005005004004003002002001001007007007007006006005004004003002002001001000000000000006006006006005005004004003002002001001001000000000000
theorem valid0_8 : checkProfile 0 {3} 8 data0_8 indices0_8 = true := by
  decide +kernel

def data0_9 : ℕ := 0xff0000000000000000007f800000bf4000005b20080ff0000002b80000015c07f800ae0bf4004f05b20040ff0000000000000000007f800000bf40000055e0070ff0000002b80000015c07f800ae0bf40048055e0050ff0000004480000022407f801120bf40071055e0020ff0000000000000000007f800000bf4000005040070ff0000002b80000015c07f800ae0bf4004105040030ff0000004480000022407f801120bf4006705040040ff000000560000002b007f801580bf4008405040010ff0000000000000000007f800000bf4000004980070ff0000002b80000015c07f800ae0bf4003a04980040ff0000004480000022407f801120bf4005c04980040ff000000560000002b007f801580bf4007504980020ff0000006200000031007f801880bf4008a04980010ff0000000000000000007f800000bf4000004020080ff0000002b80000015c07f800ae0bf4003204020040ff0000004480000022407f801120bf4005004020040ff000000560000002b007f801580bf4006504020050ff0000006200000031007f801880bf4007504020030ff0000006b00000035807f801ac0bf4008304020010ff0000000000000000007f800000bf40000033000d0ff0000002b80000015c07f800ae0bf4002503300040ff0000004480000022407f801120bf4003f03300040ff000000560000002b007f801580bf4005003300040ff0000006200000031007f801880bf4005c03300040ff0000006b00000035807f801ac0bf4006603300040ff0000007280000039407f801ca0bf4007003300020ff0000000000000000007f800000bf40000020a0140ff0000002b80000015c07f800ae0bf40011020a0060ff0000004480000022407f801120bf40025020a0040ff000000560000002b007f801580bf40032020a0030ff0000006200000031007f801880bf4003b020a0040ff0000006b00000035807f801ac0bf40041020a0030ff0000007280000039407f801ca0bf40048020a0050ff000000798000003cc07f801e60bf4004f020a0040ff0000000000000000007f800000bf4000000000110ff0000002b80000015c07f800ae0bf4000000000140ff0000004480000022407f801120bf40000000000d0ff000000560000002b007f801580bf4000000000090ff0000006200000031007f801880bf4000000000060ff0000006b00000035807f801ac0bf4000000000070ff0000007280000039407f801ca0bf4000000000070ff000000798000003cc07f801e60bf400000000008
def indices0_9 : ℕ := 0x2a02a02a02a02a02a02a02a02902902902902802802802802702702802802802702702702602602502502502402502502402302302502502402302302202102102002002102101f01f02102102001e02102001f01f01e01d01c01c01c01b01b01c01c01a01a01c01901901c01901801801c01b01b01a01a01901901801701601601601501501601601401401601601301301601601201201601601101101601601501501401401301301201201101101001000f00f00f00f00f00f00e00e00f00f00e00d00f00f00d00c00f00f00c00b00f00f00b00a00a00f00f00e00900900900f00f00f00f00e00e00d00d00c00b00b00a009009008008008008007007007007006006006006007007007006006005005007006006005005004007006006005005004003007006006005005004003003002007007007006006005005004004003002002001001007007007007006006005004004003002002001001000000000000006006006006005005004004003002002001001001000000000000
theorem valid0_9 : checkProfile 0 {0,3} 43 data0_9 indices0_9 = true := by
  decide +kernel

def data0_10 : ℕ := 0xff0000000000000000007f800000000000007f80110ff0000000000000000007f8000003cc000009de0080ff0000002b80000015c07f8009e03cc004f09de0040ff0000000000000000007f800000398000009c40070ff0000002b80000015c07f800900398004809c40040ff0000004480000022407f800e40398007209c40020ff0000000000000000007f80000035c000009a60060ff0000002b80000015c07f80084035c004209a60050ff0000004480000022407f800ce035c006709a60030ff000000560000002b007f8010a035c008509a60010ff0000000000000000007f800000310000009800070ff0000002b80000015c07f800760310003b09800040ff0000004480000022407f800b80310005c09800050ff000000560000002b007f800ea0310007509800020ff0000006200000031007f801140310008a09800010ff0000000000000000007f8000002ac0000094e0090ff0000002b80000015c07f8006402ac0032094e0040ff0000004480000022407f8009e02ac004f094e0040ff000000560000002b007f800c802ac0064094e0040ff0000006200000031007f800ea02ac0075094e0030ff0000006b00000035807f8010602ac0083094e0010ff0000000000000000007f8000002200000090800e0ff0000002b80000015c07f800480220002409080030ff0000004480000022407f8007c0220003e09080040ff000000560000002b007f8009e0220004f09080040ff0000006200000031007f800b80220005c09080040ff0000006b00000035807f800cc0220006609080040ff0000007280000039407f800e00220007009080020ff0000000000000000007f80000015c000008a60130ff0000002b80000015c07f80022015c001108a60070ff0000004480000022407f80048015c002408a60030ff000000560000002b007f80064015c003208a60040ff0000006200000031007f80076015c003b08a60030ff0000006b00000035807f80084015c004208a60040ff0000007280000039407f80090015c004808a60050ff000000798000003cc07f8009e015c004f08a60040ff0000002b80000015c07f800000000000007f80130ff0000004480000022407f800000000000007f800e0ff000000560000002b007f800000000000007f80090ff0000006200000031007f800000000000007f80070ff0000006b00000035807f800000000000007f80060ff0000007280000039407f800000000000007f80070ff000000798000003cc07f800000000000007f8008
def indices0_10 : ℕ := 0xe00e00e00e02a02a02a02a00600600600601501500e00e00d00d02a02a02a00600600600500501b01501501400e00e00d00c00c02a02a00600500500402001b01a01a01501501301300e00e00d00b02a00600500500400302402402001f01f01b01b01901901501201200e00b00a00a02a00600600500500400400300202702702402302302002001e01e01b01b01801801501501101100e00e00900902a02a00600600500500400400300300200200100102902902902902702702602602402402302202002001e01d01b01b01801701501501101001000e00e00d00800800802a02a02a02a00600600500500400300300200100100000000000002902902902902802802802802702702702602602502502402302302202202102001f01f01e01e01d01c01b01a01a01901901801701701601501501501401401301301201201101001000f00f00e00e00e00e00d00d00c00b00b00a009009008008007007007007006006006006005005004004003002002001001001000000000000
theorem valid0_10 : checkProfile 0 {1,3} 43 data0_10 indices0_10 = true := by
  decide +kernel

def data0_11 : ℕ := 0xff0000000000000000007f80000015c0000009e0040ff0000000000000000007f800000220000000e00020ff0000000000000000007f80000015c0000008e0020ff0000002b80000015c07f80022015c000a008e0020ff0000000000000000007f8000002ac000001060010ff0000000000000000007f800000220000000ca0020ff0000002b80000015c07f800480220001300ca0010ff0000000000000000007f80000015c000000820020ff0000002b80000015c07f80022015c000800820010ff0000004480000022407f80048015c001300820020ff0000000000000000007f800000310000001140010ff0000000000000000007f8000002ac000000ea0010ff0000002b80000015c07f8006402ac001800ea0020ff0000000000000000007f800000220000000b60020ff0000004480000022407f8007c0220001d00b60020ff0000000000000000007f80000015c000000760020ff0000002b80000015c07f80022015c000700760010ff000000560000002b007f80064015c001900760010ff0000000000000000007f80000035c0000010a0020ff0000000000000000007f800000310000000ec0010ff0000002b80000015c07f800760310001a00ec0020ff0000000000000000007f8000002ac000000ca0020ff0000004480000022407f8009e02ac002200ca0020ff0000000000000000007f8000002200000009c0010ff000000560000002b007f8009e02200020009c0020ff0000000000000000007f80000015c000000640010ff000000560000002b007f80064015c001400640010ff0000006200000031007f80076015c001900640020ff0000000000000000007f800000398000000e20020ff0000000000000000007f80000035c000000ce0010ff0000002b80000015c07f80084035c001500ce0020ff0000000000000000007f800000310000000b80020ff0000004480000022407f800b80310001f00b80020ff0000000000000000007f8000002ac0000009e0020ff000000560000002b007f800c802ac0021009e0020ff0000000000000000007f800000220000000780020ff0000006200000031007f800b80220001d00780020ff0000000000000000007f80000015c000000480020ff0000006b00000035807f80084015c001400480020ff0000000000000000007f8000003cc0000009e0040ff0000000000000000007f800000398000000900020ff0000002b80000015c07f800900398000a00900020ff0000000000000000007f80000035c000000840020ff0000002b80000015c07f80084035c000900840010ff0000004480000022407f800ce035c001500840010ff0000000000000000007f800000310000000760020ff0000004480000022407f800b80310001200760010ff000000560000002b007f800ea0310001900760010ff0000000000000000007f8000002ac000000640020ff000000560000002b007f800c802ac001400640010ff0000006200000031007f800ea02ac001a00640010ff0000000000000000007f800000220000000480020ff0000006200000031007f800b80220001100480010ff0000006b00000035807f800cc0220001300480020ff0000000000000000007f80000015c000000240020ff0000002b80000015c07f80022015c000000240010ff0000007280000039407f80090015c000b00240030ff0000000000000000007f800000000000000000110ff0000000000000000007f8000003cc000000000040ff0000002b80000015c07f8009e03cc000000000040ff0000000000000000007f800000398000000000030ff0000002b80000015c07f800900398000000000020ff0000004480000022407f800e40398000000000020ff0000000000000000007f80000035c000000000010ff0000002b80000015c07f80084035c000000000020ff0000004480000022407f800ce035c000000000020ff000000560000002b007f8010a035c000000000010ff0000000000000000007f800000310000000000010ff0000002b80000015c07f800760310000000000020ff0000004480000022407f800b80310000000000020ff000000560000002b007f800ea0310000000000010ff0000006200000031007f801140310000000000010ff0000000000000000007f8000002ac000000000010ff0000002b80000015c07f8006402ac000000000020ff0000004480000022407f8009e02ac000000000020ff000000560000002b007f800c802ac000000000010ff0000006200000031007f800ea02ac000000000020ff0000006b00000035807f8010602ac000000000010ff0000000000000000007f800000220000000000030ff0000002b80000015c07f800480220000000000020ff0000004480000022407f8007c0220000000000020ff000000560000002b007f8009e0220000000000020ff0000006200000031007f800b80220000000000010ff0000006b00000035807f800cc0220000000000020ff0000007280000039407f800e00220000000000020ff0000000000000000007f80000015c000000000040ff0000002b80000015c07f80022015c000000000020ff0000004480000022407f80048015c000000000010ff000000560000002b007f80064015c000000000020ff0000006200000031007f80076015c000000000010ff0000006b00000035807f80084015c000000000020ff0000007280000039407f80090015c000000000020ff000000798000003cc07f8009e015c000000000040ff0000002b80000015c07f800000000000000000130ff0000004480000022407f8000000000000000000e0ff000000560000002b007f800000000000000000090ff0000006200000031007f800000000000000000070ff0000006b00000035807f800000000000000000060ff0000007280000039407f800000000000000000070ff000000798000003cc07f80000000000000000008
def indices0_11 : ℕ := 0x6306306306302a02a02a02a00600600600606206206106106006002a02a02a00600600600500505f05e05e05d05c05c05b05a05a02a02a00600500500405905805705705605605505505405405305202a00600500500400305105105004f04f04e04e04d04d04c04b04b04a04904804802a00600600500500400400300204704704604504504404404304304204204104104004003f03f03e03e03d03d02a02a00600600500500400400300300200200100103c03c03c03c03b03b03a03a03903903803703603603503403303303203103003002f02e02e02d02d02c02b02b02b02a02a02a02a00600600500500400300300200100100000000000002902902902902802802802802702702702602602502502402302302202202102001f01f01e01e01d01c01b01a01a01901901801701701601501501501401401301301201201101001000f00f00e00e00e00e00d00d00c00b00b00a009009008008007007007007006006006006005005004004003002002001001001000000000000
theorem valid0_11 : checkProfile 0 {0,1,3} 100 data0_11 indices0_11 = true := by
  decide +kernel

def data0_12 : ℕ := 0xff0000002b8000000000000000007f800000bf40130ff0000002b8000000400000002007f800100bf40070ff000000448000000000000000007f800000bf400d0ff0000002b8000000840000004207f800210bf40040ff0000004480000008c0000004607f800230bf40050ff000000560000000000000000007f800000bf40080ff0000002b8000000c40000006207f800310bf40030ff000000448000000ec0000007607f8003b0bf40040ff000000560000000c00000006007f800300bf40040ff000000620000000000000000007f800000bf40070ff0000002b8000000ec0000007607f8003b0bf40040ff0000004480000013c0000009e07f8004f0bf40040ff000000560000001340000009a07f8004d0bf40030ff000000620000000e00000007007f800380bf40040ff0000006b0000000000000000007f800000bf40060ff0000002b8000001080000008407f800420bf40050ff00000044800000170000000b807f8005c0bf40040ff00000056000000194000000ca07f800650bf40040ff00000062000000164000000b207f800590bf40030ff0000006b0000000fc0000007e07f8003f0bf40040ff000000728000000000000000007f800000bf40070ff000000000000000000000000007f800000bf40570ff0000002b8000001200000009007f800480bf40040ff0000004480000019c000000ce07f800670bf40030ff000000560000001d8000000ec07f800760bf40030ff000000620000001d0000000e807f800740bf40030ff0000006b000000190000000c807f800640bf40030ff000000728000001140000008a07f800450bf40040ff000000798000000000000000007f800000bf40080ff0000002b80000013c0000009e07f8004f0bf40040ff000000448000001c8000000e407f800720bf40020ff000000560000002140000010a07f800850bf40020ff000000620000002240000011207f800890bf40010ff0000006b0000002080000010407f800820bf40020ff000000728000001b8000000dc07f8006e0bf40030ff000000798000001300000009807f8004c0bf4004
def indices0_12 : ℕ := 0xe00e00e00e00e00e00e00e02302302302300e00e00e00e02302300e00e00e02202202202102100e00e00e02300e00e02202102100e00e02001f01f01e00e00e02302300e00e02102100e00e02001e00e01d01c01c01b01a00e00e00e02302300e00e02102100e01e01e00e01b01a01a00e01901901801801701701601500e00e00e02302300e00e02102100e00e01e01e00e00e01a01a00e00e01501500e00e01401401301301201201101101001000f00f00e00e00e00e00e00e02302300e00e02202100e00e01f01e00e00e01b01a00e00e01601501500e00e01400f00f00f00e00e00e00e00d00d00c00c00b00a00a00900800800700700700700e00e00e00e02302302302300e00e00e02202202102100e02002001f01f01e00e01d01d01c01c01b01a00e01901901801801701601601500e00e00e01401401301301201201101001000f00f00e00e00e00e00d00d00c00b00b00a009009008008007007007007006006006006005005004004003002002001001001000000000000
theorem valid0_12 : checkProfile 0 {2,3} 36 data0_12 indices0_12 = true := by
  decide +kernel

def data0_13 : ℕ := 0xff000000000000000000000000007f8000003cc0080ff0000002b8000000000000000007f8000003cc0040ff0000002b8000000000000000007f8000003940020ff000000000000000000000000007f8000003940070ff0000002b8000000400000002007f8000a03940030ff000000448000000000000000007f8000003940020ff0000002b8000000000000000007f8000003580010ff0000002b8000000400000002007f8000903580010ff000000448000000000000000007f8000003580020ff000000000000000000000000007f8000003580070ff0000002b8000000840000004207f8001203580010ff0000004480000008c0000004607f8001503580020ff000000560000000000000000007f8000003580010ff0000002b8000000000000000007f8000003100020ff000000448000000000000000007f8000003100020ff0000002b8000000840000004207f8001003100010ff000000560000000000000000007f8000003100010ff000000000000000000000000007f8000003100070ff0000002b8000000c40000006207f8001903100010ff000000448000000ec0000007607f8001d03100020ff000000560000000c00000006007f8001903100010ff000000620000000000000000007f8000003100010ff0000002b8000000000000000007f8000002ac0020ff000000448000000000000000007f8000002ac0020ff000000560000000000000000007f8000002ac0020ff000000560000000c00000006007f8001302ac0010ff000000620000000000000000007f8000002ac0020ff000000000000000000000000007f8000002ac0080ff0000002b8000000ec0000007607f8001902ac0020ff0000004480000013c0000009e07f8002102ac0020ff000000560000001340000009a07f8002002ac0020ff000000620000000e00000007007f8001702ac0010ff0000006b0000000000000000007f8000002ac0010ff0000002b8000000000000000007f8000002200020ff000000448000000000000000007f8000002200020ff000000560000000000000000007f8000002200020ff000000620000000000000000007f8000002200020ff0000006b0000000000000000007f8000002200020ff000000000000000000000000007f80000022000d0ff0000002b8000001080000008407f8001502200020ff00000044800000170000000b807f8001f02200020ff00000056000000194000000ca07f8002202200020ff00000062000000164000000b207f8001d02200020ff0000006b0000000fc0000007e07f8001102200020ff000000728000000000000000007f8000002200020ff0000002b8000000000000000007f80000015c0020ff0000002b8000000400000002007f80000015c0010ff000000448000000000000000007f80000015c0010ff0000004480000008c0000004607f80004015c0010ff000000560000000000000000007f80000015c0010ff000000560000000c00000006007f80006015c0010ff000000620000000000000000007f80000015c0010ff000000620000000e00000007007f80007015c0010ff0000006b0000000000000000007f80000015c0020ff0000002b8000001080000008407f80009015c0010ff000000728000000000000000007f80000015c0030ff000000000000000000000000007f80000015c0140ff0000002b8000001200000009007f8000a015c0020ff0000004480000019c000000ce07f80015015c0020ff000000560000001d8000000ec07f8001a015c0010ff000000620000001d0000000e807f80018015c0020ff0000006b000000190000000c807f80013015c0010ff000000728000001140000008a07f80009015c0020ff000000798000000000000000007f80000015c0040ff0000002b8000000000000000007f8000000000040ff0000002b8000000400000002007f8000000000020ff000000448000000000000000007f8000000000020ff0000002b8000000840000004207f8000000000020ff0000004480000008c0000004607f8000000000020ff000000560000000000000000007f8000000000010ff0000002b8000000c40000006207f8000000000020ff000000448000000ec0000007607f8000000000020ff000000560000000c00000006007f8000000000010ff000000620000000000000000007f8000000000010ff0000002b8000000ec0000007607f8000000000020ff0000004480000013c0000009e07f8000000000020ff000000560000001340000009a07f8000000000010ff000000620000000e00000007007f8000000000020ff0000006b0000000000000000007f8000000000010ff0000002b8000001080000008407f8000000000020ff00000044800000170000000b807f8000000000020ff00000056000000194000000ca07f8000000000020ff00000062000000164000000b207f8000000000010ff0000006b0000000fc0000007e07f8000000000020ff000000728000000000000000007f8000000000020ff000000000000000000000000007f8000000000110ff0000002b8000001200000009007f8000000000020ff0000004480000019c000000ce07f8000000000010ff000000560000001d8000000ec07f8000000000020ff000000620000001d0000000e807f8000000000010ff0000006b000000190000000c807f8000000000020ff000000728000001140000008a07f8000000000020ff000000798000000000000000007f8000000000040ff0000002b80000013c0000009e07f8000000000040ff000000448000001c8000000e407f8000000000020ff000000560000002140000010a07f8000000000020ff000000620000002240000011207f8000000000010ff0000006b0000002080000010407f8000000000020ff000000728000001b8000000dc07f8000000000030ff000000798000001300000009807f800000000004
def indices0_13 : ℕ := 0x6306306306306306306306306206206206206006006006006106106006006005f05f05f05e05e05a05a05a05d05a05a05c05b05b05a05a05905805805705205205605605205205505505205205405305205105005004f04e04804804804d04d04804804c04c04804b04b04804a04904904804704704604604504504404303d03d03d04204203d03d04104103d03d04004003d03d03f03f03d03d03e03e03d03d03c03c03b03b03a03a03903903803803703702b02b02b02b02b02b03603602b02b03503402b02b03303202b02b03103002b02b02f02e02e02b02b02d02c02c02c02b02b02b02b02a02a02902902802702702602502502402402402400e00e00e00e02302302302300e00e00e02202202102100e02002001f01f01e00e01d01d01c01c01b01a00e01901901801801701601601500e00e00e01401401301301201201101001000f00f00e00e00e00e00d00d00c00b00b00a009009008008007007007007006006006006005005004004003002002001001001000000000000
theorem valid0_13 : checkProfile 0 {0,2,3} 100 data0_13 indices0_13 = true := by
  decide +kernel

def data0_14 : ℕ := 0xff0000002b800000040000000000000000007f80040ff0000002b800000084000000000000000007f80010ff0000004480000008c000000000000000007f80020ff0000002b800000084000000080000000407f80010ff0000002b8000000c4000000000000000007f80010ff000000448000000ec000000000000000007f80020ff000000560000000c0000000000000000007f80010ff000000560000000c00000000c0000000607f80010ff0000002b8000000ec000000000000000007f80020ff0000004480000013c000000000000000007f80020ff00000056000000134000000000000000007f80020ff000000620000000e0000000000000000007f80010ff0000002b800000108000000000000000007f80020ff00000044800000170000000000000000007f80020ff00000056000000194000000000000000007f80020ff00000062000000164000000000000000007f80020ff0000006b0000000fc000000000000000007f80020ff0000002b800000040000000100000000807f80010ff0000004480000008c000000200000001007f80010ff000000560000000c0000000260000001307f80010ff000000620000000e0000000200000001007f80010ff0000002b800000108000000140000000a07f80010ff0000002b800000120000000000000000007f80020ff0000004480000019c000000000000000007f80020ff000000560000001d8000000000000000007f80010ff000000620000001d0000000000000000007f80020ff0000006b000000190000000000000000007f80010ff00000072800000114000000000000000007f80020ff0000002b800000000000000000000000007f80130ff0000002b800000040000000140000000a07f80020ff00000044800000000000000000000000007f800d0ff0000002b800000084000000240000001207f80020ff0000004480000008c000000260000001307f80020ff00000056000000000000000000000000007f80080ff0000002b8000000c4000000320000001907f80020ff000000448000000ec0000003a0000001d07f80020ff000000560000000c0000000300000001807f80010ff00000062000000000000000000000000007f80070ff0000002b8000000ec000000340000001a07f80020ff0000004480000013c000000440000002207f80020ff00000056000000134000000420000002107f80010ff000000620000000e00000002e0000001707f80020ff0000006b000000000000000000000000007f80060ff0000002b8000001080000002a0000001507f80020ff00000044800000170000000400000002007f80020ff00000056000000194000000460000002307f80020ff000000620000001640000003c0000001e07f80010ff0000006b0000000fc000000260000001307f80020ff00000072800000000000000000000000007f80070ff00000000000000000000000000000000007f80570ff0000002b800000120000000160000000b07f80020ff0000004480000019c0000002a0000001507f80010ff000000560000001d8000000340000001a07f80020ff000000620000001d0000000320000001907f80010ff0000006b000000190000000260000001307f80020ff00000072800000114000000120000000907f80020ff00000079800000000000000000000000007f80080ff0000002b80000013c000000000000000007f80040ff000000448000001c8000000000000000007f80020ff00000056000000214000000000000000007f80020ff00000062000000224000000000000000007f80010ff0000006b000000208000000000000000007f80020ff000000728000001b8000000000000000007f80030ff00000079800000130000000000000000007f8004
def indices0_14 : ℕ := 0xe00e00e00e00e00e00e00e02302302302300e00e00e00e02302300e00e00e03f03f03f02102100e00e00e02300e00e03f02102100e00e03e03d03d01e00e00e02302300e00e02102100e00e03c01e00e03b03a03a03901a00e00e00e02302300e00e02102100e01e01e00e03801a01a00e03703703603603503503401500e00e00e02302300e00e02102100e00e01e01e00e00e01a01a00e00e01501500e00e03303303203203103103003002f02f00f00f00e00e00e00e00e00e02302300e00e02e02100e00e02d01e00e00e02c01a00e00e02b01501500e00e02a00f00f00f00e00e00e00e02902902802802702602602502402400700700700700e00e00e00e02302302302300e00e00e02202202102100e02002001f01f01e00e01d01d01c01c01b01a00e01901901801801701601601500e00e00e01401401301301201201101001000f00f00e00e00e00e00d00d00c00b00b00a009009008008007007007007006006006006005005004004003002002001001001000000000000
theorem valid0_14 : checkProfile 0 {1,2,3} 64 data0_14 indices0_14 = true := by
  decide +kernel

def data0_15 : ℕ := 0xff0000002b800000040000000000000000000000040ff0000002b800000084000000000000000000000010ff0000004480000008c000000000000000000000020ff0000002b800000084000000080000000000000010ff0000002b8000000c4000000000000000000000010ff000000448000000ec000000000000000000000020ff000000560000000c0000000000000000000000010ff000000560000000c00000000c0000000000000010ff0000002b8000000ec000000000000000000000020ff0000004480000013c000000000000000000000020ff00000056000000134000000000000000000000020ff000000620000000e0000000000000000000000010ff0000002b800000108000000000000000000000020ff00000044800000170000000000000000000000020ff00000056000000194000000000000000000000020ff00000062000000164000000000000000000000020ff0000006b0000000fc000000000000000000000020ff0000002b800000040000000100000000000000010ff0000004480000008c000000200000000000000010ff000000560000000c0000000260000000000000010ff000000620000000e0000000200000000000000010ff0000002b800000108000000140000000000000010ff0000002b800000120000000000000000000000020ff0000004480000019c000000000000000000000020ff000000560000001d8000000000000000000000010ff000000620000001d0000000000000000000000020ff0000006b000000190000000000000000000000010ff00000072800000114000000000000000000000020ff0000002b800000000000000000000000000000130ff0000002b800000040000000140000000000000020ff000000448000000000000000000000000000000d0ff0000002b800000084000000240000000000000020ff0000004480000008c000000260000000000000020ff00000056000000000000000000000000000000080ff0000002b8000000c4000000320000000000000020ff000000448000000ec0000003a0000000000000020ff000000560000000c0000000300000000000000010ff00000062000000000000000000000000000000070ff0000002b8000000ec000000340000000000000020ff0000004480000013c000000440000000000000020ff00000056000000134000000420000000000000010ff000000620000000e00000002e0000000000000020ff0000006b000000000000000000000000000000060ff0000002b8000001080000002a0000000000000020ff00000044800000170000000400000000000000020ff00000056000000194000000460000000000000020ff000000620000001640000003c0000000000000010ff0000006b0000000fc000000260000000000000020ff00000072800000000000000000000000000000070ff00000000000000000000000000000000000000570ff0000002b800000120000000160000000000000020ff0000004480000019c0000002a0000000000000010ff000000560000001d8000000340000000000000020ff000000620000001d0000000320000000000000010ff0000006b000000190000000260000000000000020ff00000072800000114000000120000000000000020ff00000079800000000000000000000000000000080ff0000002b80000013c000000000000000000000040ff000000448000001c8000000000000000000000020ff00000056000000214000000000000000000000020ff00000062000000224000000000000000000000010ff0000006b000000208000000000000000000000020ff000000728000001b8000000000000000000000030ff0000007980000013000000000000000000000004
def indices0_15 : ℕ := 0xe00e00e00e00e00e00e00e02302302302300e00e00e00e02302300e00e00e03f03f03f02102100e00e00e02300e00e03f02102100e00e03e03d03d01e00e00e02302300e00e02102100e00e03c01e00e03b03a03a03901a00e00e00e02302300e00e02102100e01e01e00e03801a01a00e03703703603603503503401500e00e00e02302300e00e02102100e00e01e01e00e00e01a01a00e00e01501500e00e03303303203203103103003002f02f00f00f00e00e00e00e00e00e02302300e00e02e02100e00e02d01e00e00e02c01a00e00e02b01501500e00e02a00f00f00f00e00e00e00e02902902802802702602602502402400700700700700e00e00e00e02302302302300e00e00e02202202102100e02002001f01f01e00e01d01d01c01c01b01a00e01901901801801701601601500e00e00e01401401301301201201101001000f00f00e00e00e00e00d00d00c00b00b00a009009008008007007007007006006006006005005004004003002002001001001000000000000
theorem valid0_15 : checkProfile 0 {0,1,2,3} 64 data0_15 indices0_15 = true := by
  decide +kernel

def data1_0 : ℕ := 0xff0000007f807f803fc0bf401fe0df200ff0ef10ff
def indices1_0 : ℕ := 0x0
theorem valid1_0 : checkProfile 1 ∅ 1 data1_0 indices1_0 = true := by
  decide +kernel

def data1_1 : ℕ := 0xff0000007f807f803fc0bf401fe0df200ec06740130ff0000007f807f803fc0bf401fe0df200d505d30170ff0000007f807f803fc0bf401fe0df200bb051d01a0ff0000007f807f803fc0bf401fe0df2009704210240ff0000007f807f803fc0bf401fe0df2006c02f402b0ff0000007f807f803fc0bf401fe0df2003501730370ff0000007f807f803fc0bf401fe0df200000000035
def indices1_1 : ℕ := 0x6006006006006006006006006006006006006006006006006006006005005005005005005005005005005005005005005005005005005005005005005005004004004004004004004004004004004004004004004004004004004004004004004004004004003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem valid1_1 : checkProfile 1 {0} 7 data1_1 indices1_1 = true := by
  decide +kernel

def data1_2 : ℕ := 0xff0000007f807f803fc0bf401d8058800ec0abc0130ff0000007f807f803fc0bf401aa04fe00d50a770170ff0000007f807f803fc0bf40176046200bb0a2901a0ff0000007f807f803fc0bf4012e038a009709bd0240ff0000007f807f803fc0bf400da028e006d093f02a0ff0000007f807f803fc0bf4006a013e003508970380ff0000007f807f803fc0bf400000000000007f8035
def indices1_2 : ℕ := 0x3003002002002002001001001001001001000000000000000000000004003003003003002002002002001001001001001001001000000000000000000000005004004004004003003003002002002002001001001001001001000000000000000000000000006006005005005005004004004003003003003002002002002002001001001001001001001001000000000000000000000000000000006006006006005005005005005004004004004003003003003003002002002002002002001001001001001001001001001001001000000000000000000000000006006006006006006005005005005005005005004004004004004004003003003003003003003002002002002002002002002002002001001001001001001001001001001000000000000000000000000000006006006006006006006005005005005005005004004004004004004004004003003003003003003003003003003003002002002002002002002002002001001001001001001001001000000000000
theorem valid1_2 : checkProfile 1 {1} 7 data1_2 indices1_2 = true := by
  decide +kernel

def data1_3 : ℕ := 0xff0000007f807f803fc0bf4012e038a008601920020ff0000007f807f803fc0bf400da028e006001200040ff0000007f807f803fc0bf4006a013e002e008a0060ff0000007f807f803fc0bf401760462009201b60010ff0000007f807f803fc0bf4012e038a0074015c0040ff0000007f807f803fc0bf400da028e005200f60040ff0000007f807f803fc0bf4006a013e002700750070ff0000007f807f803fc0bf401aa04fe009201b60010ff0000007f807f803fc0bf401760462007d01770040ff0000007f807f803fc0bf4012e038a006201260030ff0000007f807f803fc0bf400da028e004400cc0040ff0000007f807f803fc0bf4006a013e001f005d0060ff0000007f807f803fc0bf401d80588008601920020ff0000007f807f803fc0bf401aa04fe0074015c0040ff0000007f807f803fc0bf401760462006201260030ff0000007f807f803fc0bf4012e038a004b00e10040ff0000007f807f803fc0bf400da028e003200960050ff0000007f807f803fc0bf4006a013e0015003f0080ff0000007f807f803fc0bf401d80588005f011d0040ff0000007f807f803fc0bf401aa04fe005200f60050ff0000007f807f803fc0bf401760462004400cc0040ff0000007f807f803fc0bf4012e038a003200960050ff0000007f807f803fc0bf400da028e001f005d0060ff0000007f807f803fc0bf4006a013e000d002700b0ff0000007f807f803fc0bf401d80588002e008a0060ff0000007f807f803fc0bf401aa04fe002800780070ff0000007f807f803fc0bf401760462002000600060ff0000007f807f803fc0bf4012e038a0015003f0070ff0000007f807f803fc0bf400da028e000c002400a0ff0000007f807f803fc0bf4006a013e0004000c00a0ff0000007f807f803fc0bf401d80588000000000070ff0000007f807f803fc0bf401aa04fe000000000060ff0000007f807f803fc0bf401760462000000000080ff0000007f807f803fc0bf4012e038a0000000000b0ff0000007f807f803fc0bf400da028e000000000090ff0000007f807f803fc0bf4006a013e000000000080ff0000007f807f803fc0bf40000000000000000035
def indices1_3 : ℕ := 0x2402402302302302302202202202202202200000000000000000000002102002002002001f01f01f01f01e01e01e01e01e01e01e00000000000000000000001d01c01c01c01c01b01b01b01a01a01a01a01901901901901901900000000000000000000000001801801701701701701601601601501501501501401401401401401301301301301301301301300000000000000000000000000000001201201201201101101101101101001001001000f00f00f00f00f00e00e00e00e00e00e00d00d00d00d00d00d00d00d00d00d00d00000000000000000000000000c00c00c00c00c00c00b00b00b00b00b00b00b00a00a00a00a00a00a009009009009009009009008008008008008008008008008008007007007007007007007007007007000000000000000000000000000006006006006006006006005005005005005005004004004004004004004004003003003003003003003003003003003002002002002002002002002002001001001001001001001001000000000000
theorem valid1_3 : checkProfile 1 {0,1} 37 data1_3 indices1_3 = true := by
  decide +kernel

def data1_4 : ℕ := 0xff0000007f807f800000000000007f800000bf403b0ff0000007f807f800ec00ec0076086e003b0c2f0370ff0000007f807f801c801c800e408dc00720c6602c0ff0000007f807f803b003b001d809d000ec0ce00130ff0000007f807f80358035801ac09a400d60cca0160ff0000007f807f802f802f8017c097400be0cb20180ff0000007f807f802780278013c0934009e0c92020
def indices1_4 : ℕ := 0x6006005005006006004004005005006006000004004005005006006006005005006006004005006006000000004004005006006001000000004004005006006005005006006004005006000004005006001000004005006006002001001000004005005006006006005005006006004005006000004005006001000004005006002002001000004005006006003003002001000004005005006006005005006006004005005006006000004005006001000004005006002001000004005006003003002002001000004005005006006003003002001000004005005004004005005006006000000004004005006006001000004005006006002002001000004005006003003002001000004005005006006003003002002001000004004005005003003002002001000000004004000004004005005006006001000004004005006002001001000004005005006003003002002001000004005005006006003003002002001000004005005003003002001001000004004003002001000
theorem valid1_4 : checkProfile 1 {2} 7 data1_4 indices1_4 = true := by
  decide +kernel

def data1_5 : ℕ := 0xff0000007f807f802780278013c0934008c043c0010ff0000007f807f801c801c800e408dc006404140040ff0000007f807f800ec00ec0076086e003303e30060ff0000007f807f800000000000007f8000003b00080ff0000007f807f802f802f8017c0974009503e90010ff0000007f807f802780278013c0934007a03ce0040ff0000007f807f801c801c800e408dc005703ab0050ff0000007f807f800ec00ec0076086e002b037f0050ff0000007f807f800000000000007f8000003540080ff0000007f807f80358035801ac09a40093037f0010ff0000007f807f802f802f8017c0974007f036b0030ff0000007f807f802780278013c0934006703530030ff0000007f807f801c801c800e408dc004803340040ff0000007f807f800ec00ec0076086e0023030f0070ff0000007f807f800000000000007f8000002ec0080ff0000007f807f803b003b001d809d0008602e20020ff0000007f807f80358035801ac09a4007402d00030ff0000007f807f802f802f8017c0974006302bf0030ff0000007f807f802780278013c0934004f02ab0040ff0000007f807f801c801c800e408dc003502910050ff0000007f807f800ec00ec0076086e001802740080ff0000007f807f800000000000007f80000025c00b0ff0000007f807f800000000000007f8000001b00090ff0000007f807f803b003b001d809d0005f020f0040ff0000007f807f80358035801ac09a4005102010040ff0000007f807f802f802f8017c0974004401f40040ff0000007f807f802780278013c0934003501e50050ff0000007f807f801c801c800e408dc002101d10060ff0000007f807f800ec00ec0076086e000f01bf00b0ff0000007f807f800000000000007f8000000d40090ff0000007f807f800ec00ec0076086e000600da0090ff0000007f807f803b003b001d809d0002e01020060ff0000007f807f80358035801ac09a4002700fb0070ff0000007f807f802f802f8017c0974001f00f30050ff0000007f807f802780278013c0934001800ec0080ff0000007f807f801c801c800e408dc000f00e300b0ff0000007f807f800000000000007f8000000000060ff0000007f807f800ec00ec0076086e000000000090ff0000007f807f801c801c800e408dc000000000090ff0000007f807f803b003b001d809d0000000000070ff0000007f807f80358035801ac09a4000000000070ff0000007f807f802f802f8017c0974000000000080ff0000007f807f802780278013c093400000000007
def indices1_5 : ℕ := 0x2702702802802702702902902802802702702a02902902802802702702202302302202202402302202202502502402402302202202602502502402402302201c01d01d01c01c01e01d01c01f01e01d01c02001f01e01d01c01c02102002001f01e01d01d01c01501501601601501501701601501801701601501901801701601501a01a01901801701601501501b01b01a01901801701601601501500e00e01401400f00e00e01401401000f00e01401101000f00e01401201101000f00e01401301301201201101000f00e00e01401401301301201101000f00e00e00700700c00c00d00d00800800700700c00d00d00900800700c00d00d00a00a00900800700c00d00b00b00a00900800700c00c00d00d00b00b00a00a00900800700700c00c00b00b00a00a009008008007007000004004005005006006001000004004005006002001001000004005005006003003002002001000004005005006006003003002002001000004005005003003002001001000004004003002001000
theorem valid1_5 : checkProfile 1 {0,2} 43 data1_5 indices1_5 = true := by
  decide +kernel

def data1_6 : ℕ := 0xff0000007f807f800ec00ec00000000000007f80090ff0000007f807f800ec00ec000c000c000607fe0090ff0000007f807f801c801c800000000000007f80090ff0000007f807f80278027801180118008c08840010ff0000007f807f801c801c800c800c80064085c0040ff0000007f807f800ec00ec006600660033082b0060ff0000007f807f802f802f8012a012a0095088d0010ff0000007f807f80278027800f200f2007908710030ff0000007f807f801c801c800ac00ac0056084e0050ff0000007f807f800ec00ec00560056002b08230060ff0000007f807f803580358012601260093088b0010ff0000007f807f802f802f800fe00fe007f08770030ff0000007f807f80278027800cc00cc0066085e0030ff0000007f807f801c801c8008e008e0047083f0040ff0000007f807f800ec00ec004600460023081b0070ff0000007f807f803b003b0010c010c0086087e0020ff0000007f807f80358035800ea00ea0075086d0040ff0000007f807f802f802f800c800c80064085c0030ff0000007f807f802780278009e009e004f08470040ff0000007f807f801c801c8006a006a0035082d0050ff0000007f807f800ec00ec00320032001908110080ff0000007f807f80000000000000000000007f803b0ff0000007f807f803b003b000c000c0006008580040ff0000007f807f80358035800a600a60053084b0040ff0000007f807f802f802f8008c008c0046083e0040ff0000007f807f802780278006c006c0036082e0050ff0000007f807f801c801c8004400440022081a0060ff0000007f807f800ec00ec002000200010080800a0ff0000007f807f803b003b0005c005c002e08260060ff0000007f807f80358035800500050002808200070ff0000007f807f802f802f800420042002108190060ff0000007f807f80278027800300030001808100070ff0000007f807f801c801c8001e001e000f080700b0ff0000007f807f803b003b000000000000007f80070ff0000007f807f80358035800000000000007f80060ff0000007f807f802f802f800000000000007f80070ff0000007f807f80278027800000000000007f8009
def indices1_6 : ℕ := 0xf00f00900900f00f00400402302300f00f00002202202402400f00f00f01001000f00f00a00900f00f00500500400402300f00f00100000002202202400f00f01601600f00f01101000f00b00a00900f00600500402300f00f00200100100002202402400f00f00f01b01b00f00f01701600f01201101000f00c00b00a00900f00700700600500402300f00f00300300200100002202402400f00f01f01f00f00f01c01b01b00f00f01801701600f01301201101000f00d00c00b00a00900f00800800700700600500402302300f00f00300300200100002202402402002001f01f00f00f01d01d01c01c01b00f00f01901801701600f00f01401401301201101000f00e00e00d00c00b00a00900900f00f00800800700700600500400402302300300300200200100000002202202102002001f01f00f00f01e01d01c01c01b00f01a01901901801701601600f01501501401401301201101001000f00f00e00e00d00d00c00b00a009009008008007006006005004004003002001000
theorem valid1_6 : checkProfile 1 {1,2} 37 data1_6 indices1_6 = true := by
  decide +kernel

def data1_7 : ℕ := 0xff0000007f807f800ec00ec00200020000c000c0020ff0000007f807f801c801c8001e001e000b000b0020ff0000007f807f800ec00ec000c000c000400040020ff0000007f807f800ec00ec00320032000e000e0020ff0000007f807f801c801c800440044001500150010ff0000007f807f800ec00ec00200020000900090010ff0000007f807f80278027800300030000e000e0020ff0000007f807f801c801c8001e001e000900090020ff0000007f807f800ec00ec000c000c000300030010ff0000007f807f800ec00ec00460046000f000f0020ff0000007f807f801c801c8006a006a001900190010ff0000007f807f800ec00ec00320032000a000a0010ff0000007f807f802780278006c006c001900190010ff0000007f807f801c801c800440044000f000f0010ff0000007f807f800ec00ec00200020000600060010ff0000007f807f802f802f800420042000f000f0010ff0000007f807f80278027800300030000a000a0010ff0000007f807f801c801c8001e001e000600060010ff0000007f807f800ec00ec000c000c000200020010ff0000007f807f800ec00ec00560056000d000d0020ff0000007f807f801c801c8008e008e001800180010ff0000007f807f800ec00ec00460046000900090010ff0000007f807f802780278009e009e001b001b0010ff0000007f807f801c801c8006a006a001000100010ff0000007f807f800ec00ec00320032000500050010ff0000007f807f802f802f8008c008c001700170010ff0000007f807f802780278006c006c001000100010ff0000007f807f801c801c800440044000800080010ff0000007f807f800ec00ec00200020000200020010ff0000007f807f80358035800500050000c000c0020ff0000007f807f802f802f800420042000900090010ff0000007f807f80278027800300030000500050010ff0000007f807f801c801c8001e001e000200020010ff0000007f807f800ec00ec00660066000b000b0020ff0000007f807f801c801c800ac00ac001400140010ff0000007f807f800ec00ec00560056000800080020ff0000007f807f80278027800cc00cc001800180010ff0000007f807f801c801c8008e008e000e000e0010ff0000007f807f800ec00ec00460046000500050010ff0000007f807f802f802f800c800c8001700170010ff0000007f807f802780278009e009e001000100010ff0000007f807f801c801c8006a006a000800080010ff0000007f807f800ec00ec00320032000200020010ff0000007f807f80358035800a600a6001200120010ff0000007f807f802f802f8008c008c000d000d0010ff0000007f807f802780278006c006c000800080010ff0000007f807f801c801c800440044000200020010ff0000007f807f803b003b0005c005c000a000a0020ff0000007f807f80358035800500050000700070020ff0000007f807f802f802f800420042000500050010ff0000007f807f80278027800300030000200020010ff0000007f807f800ec00ec00000000000000000090ff0000007f807f801c801c800c800c8000b000b0020ff0000007f807f800ec00ec00660066000400040020ff0000007f807f80278027800f200f2000e000e0020ff0000007f807f801c801c800ac00ac000900090020ff0000007f807f800ec00ec00560056000300030010ff0000007f807f802f802f800fe00fe000e000e0010ff0000007f807f80278027800cc00cc000a000a0010ff0000007f807f801c801c8008e008e000600060010ff0000007f807f800ec00ec00460046000200020010ff0000007f807f80358035800ea00ea000c000c0020ff0000007f807f802f802f800c800c8000800080010ff0000007f807f802780278009e009e000500050010ff0000007f807f801c801c8006a006a000200020010ff0000007f807f803b003b000c000c0000900090020ff0000007f807f80358035800a600a6000700070010ff0000007f807f802f802f8008c008c000400040010ff0000007f807f802780278006c006c000200020010ff0000007f807f803b003b0005c005c000300030020ff0000007f807f80358035800500050000200020020ff0000007f807f802f802f800420042000100010010ff0000007f807f800ec00ec000c000c000000000050ff0000007f807f801c801c800000000000000000090ff0000007f807f80278027801180118000000000010ff0000007f807f801c801c800c800c8000000000020ff0000007f807f800ec00ec00660066000000000020ff0000007f807f802f802f8012a012a000000000010ff0000007f807f80278027800f200f2000000000010ff0000007f807f801c801c800ac00ac000000000020ff0000007f807f800ec00ec00560056000000000010ff0000007f807f80358035801260126000000000010ff0000007f807f802f802f800fe00fe000000000020ff0000007f807f80278027800cc00cc000000000010ff0000007f807f801c801c8008e008e000000000010ff0000007f807f800ec00ec00460046000000000020ff0000007f807f803b003b0010c010c000000000020ff0000007f807f80358035800ea00ea000000000020ff0000007f807f802f802f800c800c8000000000010ff0000007f807f802780278009e009e000000000010ff0000007f807f801c801c8006a006a000000000010ff0000007f807f800ec00ec00320032000000000030ff0000007f807f800000000000000000000000003b0ff0000007f807f803b003b000c000c0000000000020ff0000007f807f80358035800a600a6000000000020ff0000007f807f802f802f8008c008c000000000010ff0000007f807f802780278006c006c000000000010ff0000007f807f801c801c800440044000000000020ff0000007f807f800ec00ec00200020000000000050ff0000007f807f803b003b0005c005c000000000020ff0000007f807f80358035800500050000000000010ff0000007f807f802f802f800420042000000000020ff0000007f807f80278027800300030000000000020ff0000007f807f801c801c8001e001e000000000050ff0000007f807f803b003b000000000000000000070ff0000007f807f80358035800000000000000000060ff0000007f807f802f802f800000000000000000070ff0000007f807f8027802780000000000000000009
def indices1_7 : ℕ := 0xf00f06b06b00f00f06a06a06906900f00f00002202203803800f00f00f06806800f00f06706600f00f06506506406406300f00f00100000002202203800f00f06206200f00f06106000f05f05e05d00f05c05b05a05900f00f00200100100002203803800f00f00f05805800f00f05705600f05505405300f05205105004f00f04e04e04d04c04b02300f00f00300300200100002203803800f00f04a04a00f00f04904804800f00f04704604500f04404304204100f04003f03e03d00900f03c03c03b03b03a03900402302300f00f00300300200100002203803803703703603600f00f03503503403403300f00f03203103002f00f00f02e02e02d02c02b01000f02a02a02902802700a00900900f00f02602602502502400500400402302300300300200200100000002202202102002001f01f00f00f01e01d01c01c01b00f01a01901901801701601600f01501501401401301201101001000f00f00e00e00d00d00c00b00a009009008008007006006005004004003002001000
theorem valid1_7 : checkProfile 1 {0,1,2} 108 data1_7 indices1_7 = true := by
  decide +kernel

def data1_8 : ℕ := 0xff0000000000000000007f800000bf400000df20360ff0000001b0000000d807f8006c0bf400360df20380ff000000370000001b807f800dc0bf4006e0df202d0ff0000004d80000026c07f801360bf4009b0df20210ff0000005e0000002f007f801780bf400bc0df201a0ff0000006b00000035807f801ac0bf400d60df20160ff000000760000003b007f801d80bf400ec0df2013
def indices1_8 : ℕ := 0x6006006006005005006006005005004004006005005004004003003006006006005005006005004004006006005005004003003006005005004004003002006006006005005006005004006005004003006005004003002002006005005004003002002001006006006006005005006005004006005004003006005004003002006006005004003002001001006006005004003002001001000000006006005005006005005004004006005004003006005004003002006005004003002001006006005005004003002001001000000005005004003002001000000006006005005004004006006005005004003003006005004003002002006006005004003002001006006005004003002001001000000005005004004003002001001000000004004003003002001001000000006005005004004003003006005004004003002006005005004003002002001006006005005004003002001001000000005005004004003002001000000004004003002002001000000003002001000
theorem valid1_8 : checkProfile 1 {3} 7 data1_8 indices1_8 = true := by
  decide +kernel

def data1_9 : ℕ := 0xff0000000000000000007f800000bf4000005880070ff0000001b0000000d807f8006c0bf4002f05880060ff000000370000001b807f800dc0bf4006105880040ff0000004d80000026c07f801360bf4008a05880020ff0000000000000000007f800000bf4000004fe0070ff0000001b0000000d807f8006c0bf4002804fe0070ff000000370000001b807f800dc0bf4005304fe0050ff0000004d80000026c07f801360bf4007704fe0030ff0000005e0000002f007f801780bf4009304fe0010ff0000000000000000007f800000bf4000004620070ff0000001b0000000d807f8006c0bf4002104620070ff000000370000001b807f800dc0bf4004504620040ff0000004d80000026c07f801360bf4006504620030ff0000005e0000002f007f801780bf4007e04620040ff0000006b00000035807f801ac0bf4009304620010ff0000000000000000007f800000bf40000038a00b0ff0000001b0000000d807f8006c0bf40016038a0070ff000000370000001b807f800dc0bf40033038a0050ff0000004d80000026c07f801360bf4004e038a0040ff0000005e0000002f007f801780bf40063038a0030ff0000006b00000035807f801ac0bf40075038a0040ff000000760000003b007f801d80bf40086038a0020ff0000000000000000007f800000bf4000002880080ff0000001b0000000d807f8006c0bf4000e028800b0ff000000370000001b807f800dc0bf4002002880070ff0000004d80000026c07f801360bf4003402880050ff0000005e0000002f007f801780bf4004402880040ff0000006b00000035807f801ac0bf4005202880040ff000000760000003b007f801d80bf4005f02880040ff0000000000000000007f800000bf40000013e0090ff0000001b0000000d807f8006c0bf40005013e0090ff000000370000001b807f800dc0bf4000e013e00a0ff0000004d80000026c07f801360bf40018013e0080ff0000005e0000002f007f801780bf40020013e0060ff0000006b00000035807f801ac0bf40028013e0070ff000000760000003b007f801d80bf4002e013e0060ff0000000000000000007f800000bf4000000000050ff0000001b0000000d807f8006c0bf4000000000090ff000000370000001b807f800dc0bf40000000000a0ff0000004d80000026c07f801360bf4000000000080ff0000005e0000002f007f801780bf4000000000080ff0000006b00000035807f801ac0bf4000000000060ff000000760000003b007f801d80bf400000000007
def indices1_9 : ℕ := 0x2a02a02a02a02902902a02a02902902802802a02902902802802702702602602602502502602502402402602602502502402302302602502502402402302202102102102002002102001f02102001f01e02102001f01e01d01d02102002001f01e01d01d01c01b01b01b01b01a01a01b01a01901b01a01901801b01a01901801701b01b01a01901801701601601b01b01a01901801701601601501501401401301301401301301201201401301201101401301201101001401301201101000f01401401301301201101000f00f00e00e01301301201101000f00e00e00d00d00c00c00b00b00d00d00c00c00b00a00a00d00c00b00a00900900d00d00c00b00a00900800d00d00c00b00a00900800800700700c00c00b00b00a00900800800700700b00b00a00a009008008007007006005005004004003003006005004004003002006005005004003002002001006006005005004003002001001000000005005004004003002001000000004004003002002001000000003002001000
theorem valid1_9 : checkProfile 1 {0,3} 43 data1_9 indices1_9 = true := by
  decide +kernel

def data1_10 : ℕ := 0xff0000000000000000007f800000000000007f80050ff0000000000000000007f8000000d4000008620090ff0000001b0000000d807f800000000000007f80090ff0000000000000000007f8000001b4000008d20080ff0000001b0000000d807f8000a00d40005086200a0ff000000370000001b807f800000000000007f80090ff0000000000000000007f8000003b0000009d00070ff0000001b0000000d807f8005e03b0002f09d00060ff000000370000001b807f800c203b0006109d00040ff0000004d80000026c07f8011403b0008a09d00020ff0000000000000000007f800000354000009a20070ff0000001b0000000d807f800500354002809a20070ff000000370000001b807f800a60354005309a20050ff0000004d80000026c07f800ee0354007709a20030ff0000005e0000002f007f801260354009309a20010ff0000000000000000007f8000002ec0000096e0070ff0000001b0000000d807f8004202ec0021096e0070ff000000370000001b807f8008a02ec0045096e0040ff0000004d80000026c07f800ca02ec0065096e0030ff0000005e0000002f007f800fc02ec007e096e0040ff0000006b00000035807f8012602ec0093096e0010ff0000000000000000007f80000025c0000092600b0ff0000001b0000000d807f8002c025c001609260080ff000000370000001b807f80064025c003209260050ff0000004d80000026c07f8009a025c004d09260040ff0000005e0000002f007f800c4025c006209260030ff0000006b00000035807f800e8025c007409260030ff000000760000003b007f8010c025c008609260020ff0000001b0000000d807f8001c01b4000e08d20090ff000000370000001b807f8004201b4002108d20080ff0000004d80000026c07f8006801b4003408d20050ff0000005e0000002f007f8008801b4004408d20040ff0000006b00000035807f800a401b4005208d20040ff000000760000003b007f800c001b4006008d20040ff000000370000001b807f8001c00d4000e086200a0ff0000004d80000026c07f8002e00d4001708620070ff0000005e0000002f007f8004000d4002008620070ff0000006b00000035807f8004e00d4002708620070ff000000760000003b007f8005c00d4002e08620060ff0000004d80000026c07f800000000000007f80090ff0000005e0000002f007f800000000000007f80070ff0000006b00000035807f800000000000007f80070ff000000760000003b007f800000000000007f8007
def indices1_10 : ℕ := 0x1501502702700e00e02902902602600800802a02802802502500300301b01501501401402700e00d00d02902902602600800700702a02802802502500300202001b01b01a01a01501401302700e00d00c02902600800700600602a02802802500300200200102402402002001f01f01b01a01901501401301202700e00d00c00b02902902600800700600500502a02a02802500300200100100000002402402302302001f01f01e01e01b01a01901801501401301201102700e00d00c00b00a02902902602600800700600500500400402802802500300200100000002402402302302202202002001f01f01e01d01d01b01a01901801701701501501401301201101002702700e00d00c00b00a00a00900902602600800800700600500500400402502500300300200100100000002402302302202202102102001f01e01e01d01c01b01a01a01901801701701601501501401401301201101001000f00f00e00e00d00d00c00b00a009009008008007006006005004004003002001000
theorem valid1_10 : checkProfile 1 {1,3} 43 data1_10 indices1_10 = true := by
  decide +kernel

def data1_11 : ℕ := 0xff0000000000000000007f80000025c0000010c0020ff0000000000000000007f8000001b4000000c00020ff0000001b0000000d807f8001c01b4000b00c00020ff0000000000000000007f8000000d40000005c0020ff0000001b0000000d807f8000a00d40004005c0020ff000000370000001b807f8001c00d4000b005c0020ff0000000000000000007f8000002ec000001240010ff0000000000000000007f80000025c000000e80020ff0000001b0000000d807f8002c025c000d00e80020ff0000000000000000007f8000001b4000000a40010ff0000001b0000000d807f8001c01b4000800a40010ff000000370000001b807f8004201b4001300a40020ff0000000000000000007f8000000d40000004e0020ff0000001b0000000d807f8000a00d40003004e0020ff000000370000001b807f8001c00d40008004e0010ff0000004d80000026c07f8002e00d4000d004e0020ff0000000000000000007f800000354000001240010ff0000000000000000007f8000002ec000000fa0020ff0000001b0000000d807f8004202ec001000fa0020ff0000000000000000007f80000025c000000c40010ff0000001b0000000d807f8002c025c000a00c40010ff000000370000001b807f80064025c001700c40010ff0000000000000000007f8000001b4000000880010ff0000001b0000000d807f8001c01b4000600880010ff000000370000001b807f8004201b4000e00880010ff0000004d80000026c07f8006801b4001800880010ff0000000000000000007f8000000d40000003e0010ff0000001b0000000d807f8000a00d40002003e0010ff000000370000001b807f8001c00d40005003e0010ff0000004d80000026c07f8002e00d40009003e0010ff0000005e0000002f007f8004000d4000e003e0020ff0000000000000000007f8000003b00000010c0020ff0000000000000000007f800000354000000e80020ff0000001b0000000d807f800500354000d00e80020ff0000000000000000007f8000002ec000000c40010ff0000001b0000000d807f8004202ec000a00c40010ff000000370000001b807f8008a02ec001800c40010ff0000000000000000007f80000025c000000960010ff0000001b0000000d807f8002c025c000500960010ff000000370000001b807f80064025c000f00960010ff0000004d80000026c07f8009a025c001b00960010ff0000000000000000007f8000001b4000000640010ff0000001b0000000d807f8001c01b4000200640010ff000000370000001b807f8004201b4000800640010ff0000004d80000026c07f8006801b4001000640010ff0000005e0000002f007f8008801b4001700640010ff0000000000000000007f8000000d40000002a0020ff0000001b0000000d807f8000a00d40000002a0010ff000000370000001b807f8001c00d40002002a0010ff0000004d80000026c07f8002e00d40005002a0010ff0000005e0000002f007f8004000d40009002a0010ff0000006b00000035807f8004e00d4000c002a0020ff0000000000000000007f800000000000000000050ff0000000000000000007f8000003b0000000be0020ff0000001b0000000d807f8005e03b0000b00be0020ff0000000000000000007f800000354000000a40010ff0000001b0000000d807f800500354000800a40020ff000000370000001b807f800a60354001300a40020ff0000000000000000007f8000002ec000000880010ff0000001b0000000d807f8004202ec000600880010ff000000370000001b807f8008a02ec000e00880010ff0000004d80000026c07f800ca02ec001900880010ff0000000000000000007f80000025c000000640010ff0000001b0000000d807f8002c025c000200640010ff000000370000001b807f80064025c000700640010ff0000004d80000026c07f8009a025c001000640010ff0000005e0000002f007f800c4025c001700640010ff0000000000000000007f8000001b40000003e0010ff0000001b0000000d807f8001c01b40000003e0010ff000000370000001b807f8004201b40002003e0010ff0000004d80000026c07f8006801b40008003e0010ff0000005e0000002f007f8008801b4000d003e0010ff0000006b00000035807f800a401b40012003e0010ff0000000000000000007f8000000d40000001a0020ff0000001b0000000d807f8000a00d40000001a0020ff000000370000001b807f8001c00d40000001a0010ff0000004d80000026c07f8002e00d40002001a0010ff0000005e0000002f007f8004000d40005001a0010ff0000006b00000035807f8004e00d40007001a0020ff000000760000003b007f8005c00d4000a001a0020ff0000001b0000000d807f800000000000000000090ff0000000000000000007f8000003b00000005c0020ff0000001b0000000d807f8005e03b00004005c0020ff000000370000001b807f800c203b0000b005c0020ff0000000000000000007f800000354000000500020ff0000001b0000000d807f800500354000300500020ff000000370000001b807f800a60354000900500010ff0000004d80000026c07f800ee0354000f00500020ff0000000000000000007f8000002ec000000400010ff0000001b0000000d807f8004202ec000200400010ff000000370000001b807f8008a02ec000600400010ff0000004d80000026c07f800ca02ec000b00400010ff0000005e0000002f007f800fc02ec000f00400020ff0000000000000000007f80000025c0000002a0020ff0000001b0000000d807f8002c025c0000002a0010ff000000370000001b807f80064025c0002002a0010ff0000004d80000026c07f8009a025c0006002a0010ff0000005e0000002f007f800c4025c0009002a0010ff0000006b00000035807f800e8025c000d002a0010ff0000000000000000007f8000001b4000000180020ff0000001b0000000d807f8001c01b4000000180010ff000000370000001b807f8004201b4000000180010ff0000004d80000026c07f8006801b4000200180010ff0000005e0000002f007f8008801b4000400180010ff0000006b00000035807f800a401b4000700180020ff000000760000003b007f800c001b4000900180020ff0000001b0000000d807f8000a00d4000000080020ff000000370000001b807f8001c00d4000000080020ff0000004d80000026c07f8002e00d4000000080010ff0000005e0000002f007f8004000d4000100080010ff0000006b00000035807f8004e00d4000200080020ff000000760000003b007f8005c00d4000300080020ff000000370000001b807f800000000000000000090ff0000000000000000007f8000003b0000000000010ff0000001b0000000d807f8005e03b0000000000020ff000000370000001b807f800c203b0000000000020ff0000004d80000026c07f8011403b0000000000020ff0000000000000000007f800000354000000000010ff0000001b0000000d807f800500354000000000010ff000000370000001b807f800a60354000000000020ff0000004d80000026c07f800ee0354000000000010ff0000005e0000002f007f801260354000000000010ff0000000000000000007f8000002ec000000000010ff0000001b0000000d807f8004202ec000000000020ff000000370000001b807f8008a02ec000000000010ff0000004d80000026c07f800ca02ec000000000010ff0000005e0000002f007f800fc02ec000000000020ff0000006b00000035807f8012602ec000000000010ff0000000000000000007f80000025c000000000020ff0000001b0000000d807f8002c025c000000000020ff000000370000001b807f80064025c000000000010ff0000004d80000026c07f8009a025c000000000010ff0000005e0000002f007f800c4025c000000000010ff0000006b00000035807f800e8025c000000000020ff000000760000003b007f8010c025c000000000020ff0000001b0000000d807f8001c01b4000000000020ff000000370000001b807f8004201b4000000000020ff0000004d80000026c07f8006801b4000000000010ff0000005e0000002f007f8008801b4000000000010ff0000006b00000035807f800a401b4000000000010ff000000760000003b007f800c001b4000000000020ff000000370000001b807f8001c00d4000000000020ff0000004d80000026c07f8002e00d4000000000010ff0000005e0000002f007f8004000d4000000000020ff0000006b00000035807f8004e00d4000000000010ff000000760000003b007f8005c00d4000000000020ff0000004d80000026c07f800000000000000000090ff0000005e0000002f007f800000000000000000070ff0000006b00000035807f800000000000000000070ff000000760000003b007f80000000000000000007
def indices1_11 : ℕ := 0x9509509409409309309209209109109009006104504502502500300308f08e08e08d08d08c08b08a08a08908908808808708608606104504502502500300208508408408308308208108007f07e07d07c07b07a07907807707706104504502500300200200107607607507507407407307207107006f06e06d06c06b06a06906806706706606506406306206206106104502500300200100100000006006005f05f05e05d05d05c05c05b05a05905805705605505405305205105004f04e04d04c04c04b04b04a04904804704704604604504502500300200100000004404404304304204204104104004003f03e03e03d03c03b03a03903903803803703603503403303203203103002f02e02d02d02c02c02b02b02a02a02902802702702602602502500300300200100100000002402302302202202102102001f01e01e01d01c01b01a01a01901801701701601501501401401301201101001000f00f00e00e00d00d00c00b00a009009008008007006006005004004003002001000
theorem valid1_11 : checkProfile 1 {0,1,3} 150 data1_11 indices1_11 = true := by
  decide +kernel

def data1_12 : ℕ := 0xff0000001b0000000000000000007f800000bf400a0ff0000001b0000000180000000c07f800060bf40090ff000000370000000000000000007f800000bf400a0ff0000001b0000000400000002007f800100bf400b0ff000000370000000400000002007f800100bf40090ff0000004d8000000000000000007f800000bf400b0ff0000001b0000000600000003007f800180bf40070ff0000003700000008c0000004607f800230bf40080ff0000004d8000000680000003407f8001a0bf40060ff0000005e0000000000000000007f800000bf40080ff0000001b0000000840000004207f800210bf40070ff000000370000000d80000006c07f800360bf40050ff0000004d8000000d80000006c07f800360bf40050ff0000005e0000000940000004a07f800250bf40070ff0000006b0000000000000000007f800000bf40060ff000000000000000000000000007f800000bf40360ff0000001b00000009c0000004e07f800270bf40060ff000000370000001180000008c07f800460bf40040ff0000004d800000144000000a207f800510bf40040ff0000005e00000011c0000008e07f800470bf40040ff0000006b0000000b40000005a07f8002d0bf40080ff000000760000000000000000007f800000bf40080ff0000001b0000000b80000005c07f8002e0bf40060ff0000003700000014c000000a607f800530bf40050ff0000004d800000198000000cc07f800660bf40030ff0000005e00000019c000000ce07f800670bf40030ff0000006b000000158000000ac07f800560bf40040ff000000760000000cc0000006607f800330bf40060ff00000037000000180000000c007f800600bf40040ff0000004d8000001dc000000ee07f800770bf40030ff0000005e0000002000000010007f800800bf40030ff0000006b0000001e8000000f407f8007a0bf40030ff00000076000000190000000c807f800640bf40040ff0000004d8000002240000011207f800890bf40010ff0000005e0000002500000012807f800940bf40010ff0000006b0000002580000012c07f800960bf40010ff000000760000002300000011807f8008c0bf4001
def indices1_12 : ℕ := 0x1501501501502402401501502302302202201502102102002001f01f01501501502402401502302202201501502102102001f01f01501e01e01d01d01c01b01501501502402401502302201502102001f01501e01d01c01b01b01501a01a01901801701701601501501501502402401502302201502102001f01501e01d01c01b01501501a01901801701601601501501401301201101001000f00f01501502402401502302302202201502102001f01501e01d01c01b01501a01901801701601501501401401301201101001000f00f00e00e00d00c00b00a00900901501502302302202201501502102102001f01f01501e01d01c01b01b01501501a01901801701601501501401301201101001000f00f00e00e00d00d00c00b00a00a00900900800800700700600500500400401502102102002001f01f01501e01d01d01c01b01501a01a01901801701701601501501401401301201101001000f00f00e00e00d00d00c00b00a009009008008007006006005004004003002001000
theorem valid1_12 : checkProfile 1 {2,3} 37 data1_12 indices1_12 = true := by
  decide +kernel

def data1_13 : ℕ := 0xff0000001b0000000000000000007f8000003b00020ff0000001b0000000180000000c07f8000403b00020ff000000370000000000000000007f8000003b00020ff000000000000000000000000007f8000003b00070ff0000001b0000000400000002007f8000c03b00020ff000000370000000400000002007f8000c03b00020ff0000004d8000000000000000007f8000003b00020ff0000001b0000000000000000007f8000003540020ff0000001b0000000180000000c07f8000303540010ff000000370000000000000000007f8000003540020ff0000001b0000000400000002007f8000903540020ff000000370000000400000002007f8000903540010ff0000004d8000000000000000007f8000003540020ff000000000000000000000000007f8000003540070ff0000001b0000000600000003007f8000e03540020ff0000003700000008c0000004607f8001503540020ff0000004d8000000680000003407f8000f03540010ff0000005e0000000000000000007f8000003540010ff0000001b0000000000000000007f8000002ec0020ff0000001b0000000180000000c07f8000202ec0010ff000000370000000000000000007f8000002ec0010ff0000001b0000000400000002007f8000602ec0010ff000000370000000400000002007f8000602ec0010ff0000004d8000000000000000007f8000002ec0010ff0000001b0000000600000003007f8000a02ec0010ff0000003700000008c0000004607f8000f02ec0010ff0000004d8000000680000003407f8000b02ec0010ff0000005e0000000000000000007f8000002ec0020ff000000000000000000000000007f8000002ec0070ff0000001b0000000840000004207f8000f02ec0020ff000000370000000d80000006c07f8001902ec0010ff0000004d8000000d80000006c07f8001902ec0010ff0000005e0000000940000004a07f8001102ec0020ff0000006b0000000000000000007f8000002ec0010ff0000001b0000000000000000007f80000025c0020ff0000001b0000000180000000c07f80000025c0010ff000000370000000000000000007f80000025c0010ff0000001b0000000400000002007f80002025c0010ff000000370000000400000002007f80002025c0010ff0000004d8000000000000000007f80000025c0010ff0000001b0000000600000003007f80005025c0010ff0000003700000008c0000004607f80008025c0010ff0000004d8000000680000003407f80006025c0010ff0000005e0000000000000000007f80000025c0010ff0000001b0000000840000004207f80009025c0010ff000000370000000d80000006c07f80010025c0010ff0000004d8000000d80000006c07f80010025c0010ff0000005e0000000940000004a07f8000b025c0010ff0000006b0000000000000000007f80000025c0020ff000000000000000000000000007f80000025c00b0ff0000001b00000009c0000004e07f8000c025c0010ff000000370000001180000008c07f80017025c0010ff0000004d800000144000000a207f8001c025c0010ff0000005e00000011c0000008e07f80018025c0010ff0000006b0000000b40000005a07f8000f025c0020ff000000760000000000000000007f80000025c0020ff0000001b0000000000000000007f8000001b00020ff0000001b0000000180000000c07f8000001b00020ff000000370000000000000000007f8000001b00020ff0000001b0000000400000002007f8000001b00010ff000000370000000400000002007f8000001b00010ff0000004d8000000000000000007f8000001b00010ff0000001b0000000600000003007f8000201b00010ff0000003700000008c0000004607f8000201b00010ff0000004d8000000680000003407f8000201b00010ff0000005e0000000000000000007f8000001b00010ff0000001b0000000840000004207f8000501b00010ff000000370000000d80000006c07f8000801b00010ff0000004d8000000d80000006c07f8000701b00010ff0000005e0000000940000004a07f8000601b00010ff0000006b0000000000000000007f8000001b00010ff000000000000000000000000007f8000001b00080ff0000001b00000009c0000004e07f8000701b00020ff000000370000001180000008c07f8000d01b00010ff0000004d800000144000000a207f8001001b00010ff0000005e00000011c0000008e07f8000d01b00010ff0000006b0000000b40000005a07f8000901b00020ff000000760000000000000000007f8000001b00020ff0000001b0000000b80000005c07f8000a01b00020ff0000003700000014c000000a607f8001201b00010ff0000004d800000198000000cc07f8001701b00010ff0000005e00000019c000000ce07f8001801b00010ff0000006b000000158000000ac07f8001301b00010ff000000760000000cc0000006607f8000b01b00020ff0000001b0000000180000000c07f8000000d40020ff000000370000000000000000007f8000000d40020ff0000001b0000000400000002007f8000000d40020ff000000370000000400000002007f8000000d40010ff0000004d8000000000000000007f8000000d40020ff0000001b0000000600000003007f8000000d40010ff0000003700000008c0000004607f8000000d40010ff0000004d8000000680000003407f8000000d40010ff0000005e0000000000000000007f8000000d40020ff0000001b0000000840000004207f8000100d40010ff000000370000000d80000006c07f8000200d40010ff0000004d8000000d80000006c07f8000200d40010ff0000005e0000000940000004a07f8000200d40010ff0000006b0000000000000000007f8000000d40010ff000000000000000000000000007f8000000d40090ff0000001b00000009c0000004e07f8000200d40010ff000000370000001180000008c07f8000400d40010ff0000004d800000144000000a207f8000600d40010ff0000005e00000011c0000008e07f8000500d40010ff0000006b0000000b40000005a07f8000300d40020ff000000760000000000000000007f8000000d40020ff0000001b0000000b80000005c07f8000300d40020ff0000003700000014c000000a607f8000700d40020ff0000004d800000198000000cc07f8000900d40010ff0000005e00000019c000000ce07f8000a00d40010ff0000006b000000158000000ac07f8000800d40020ff000000760000000cc0000006607f8000400d40020ff00000037000000180000000c007f8000a00d40020ff0000004d8000001dc000000ee07f8000d00d40020ff0000005e0000002000000010007f8000e00d40010ff0000006b0000001e8000000f407f8000e00d40020ff00000076000000190000000c807f8000b00d40020ff0000001b0000000400000002007f8000000000020ff000000370000000400000002007f8000000000020ff0000004d8000000000000000007f8000000000020ff0000001b0000000600000003007f8000000000010ff0000003700000008c0000004607f8000000000020ff0000004d8000000680000003407f8000000000010ff0000005e0000000000000000007f8000000000010ff0000001b0000000840000004207f8000000000020ff000000370000000d80000006c07f8000000000010ff0000004d8000000d80000006c07f8000000000010ff0000005e0000000940000004a07f8000000000020ff0000006b0000000000000000007f8000000000010ff000000000000000000000000007f8000000000050ff0000001b00000009c0000004e07f8000000000020ff000000370000001180000008c07f8000000000010ff0000004d800000144000000a207f8000000000010ff0000005e00000011c0000008e07f8000000000010ff0000006b0000000b40000005a07f8000000000020ff000000760000000000000000007f8000000000020ff0000001b0000000b80000005c07f8000000000020ff0000003700000014c000000a607f8000000000020ff0000004d800000198000000cc07f8000000000010ff0000005e00000019c000000ce07f8000000000010ff0000006b000000158000000ac07f8000000000010ff000000760000000cc0000006607f8000000000020ff00000037000000180000000c007f8000000000020ff0000004d8000001dc000000ee07f8000000000010ff0000005e0000002000000010007f8000000000020ff0000006b0000001e8000000f407f8000000000010ff00000076000000190000000c807f8000000000020ff0000004d8000002240000011207f8000000000010ff0000005e0000002500000012807f8000000000010ff0000006b0000002580000012c07f8000000000010ff000000760000002300000011807f800000000001
def indices1_13 : ℕ := 0x9209209209209509509209209409409309309209109109009008f08f08808808808e08e08808d08c08c08808808b08b08a08908908808708708608608508407907907908308307908208107908007f07e07907d07c07b07a07a07907807807707607507507406406406406407307306407207106407006f06e06406d06c06b06a06406406906806706606506506406406306206106005f05f05e05e04e04e05d05d04e05c05c05b05b04e05a05905804e05705605505404e05305205105004f04e04e04d04d04c04b04a04904904804804704704604504404304204203303304104104004003303303f03f03e03d03d03303c03b03a03903903303303803703603503403303303203103002f02e02e02d02d02c02c02b02b02a02902802802702702602602502502402302302202201502102102002001f01f01501e01d01d01c01b01501a01a01901801701701601501501401401301201101001000f00f00e00e00d00d00c00b00a009009008008007006006005004004003002001000
theorem valid1_13 : checkProfile 1 {0,2,3} 150 data1_13 indices1_13 = true := by
  decide +kernel

def data1_14 : ℕ := 0xff0000001b000000018000000000000000007f80040ff0000001b000000040000000000000000007f80050ff00000037000000040000000000000000007f80040ff0000001b000000060000000000000000007f80030ff0000003700000008c000000000000000007f80030ff0000004d800000068000000000000000007f80020ff0000001b000000084000000000000000007f80020ff000000370000000d8000000000000000007f80010ff0000004d8000000d8000000000000000007f80010ff0000005e000000094000000000000000007f80020ff0000001b000000018000000040000000207f80010ff0000001b000000040000000040000000207f80010ff00000037000000040000000040000000207f80010ff0000001b000000060000000040000000207f80010ff0000003700000008c000000040000000207f80010ff0000004d800000068000000040000000207f80010ff0000001b000000084000000020000000107f80010ff000000370000000d8000000040000000207f80010ff0000004d8000000d8000000040000000207f80010ff0000005e000000094000000040000000207f80010ff0000001b00000009c000000000000000007f80010ff00000037000000118000000000000000007f80010ff0000004d800000144000000000000000007f80010ff0000005e00000011c000000000000000007f80010ff0000006b0000000b4000000000000000007f80020ff0000001b000000000000000000000000007f800a0ff0000001b000000018000000060000000307f80020ff0000001b0000000400000000c0000000607f80010ff000000370000000400000000c0000000607f80010ff0000001b0000000600000000a0000000507f80010ff0000003700000008c0000000e0000000707f80010ff0000004d8000000680000000c0000000607f80010ff0000001b0000000840000000a0000000507f80010ff000000370000000d8000000100000000807f80010ff0000004d8000000d80000000e0000000707f80010ff0000005e0000000940000000c0000000607f80010ff0000001b00000009c000000040000000207f80020ff000000370000001180000000a0000000507f80010ff0000004d8000001440000000c0000000607f80010ff0000005e00000011c0000000a0000000507f80010ff0000006b0000000b4000000060000000307f80020ff0000001b0000000b8000000000000000007f80020ff0000003700000014c000000000000000007f80010ff0000004d800000198000000000000000007f80010ff0000005e00000019c000000000000000007f80010ff0000006b000000158000000000000000007f80010ff000000760000000cc000000000000000007f80020ff0000001b000000018000000080000000407f80020ff00000037000000000000000000000000007f800a0ff0000001b000000040000000120000000907f80020ff00000037000000040000000120000000907f80010ff0000001b000000060000000140000000a07f80010ff0000003700000008c0000001c0000000e07f80010ff0000004d800000068000000160000000b07f80010ff0000001b000000084000000120000000907f80010ff000000370000000d80000001e0000000f07f80010ff0000004d8000000d80000001e0000000f07f80010ff0000005e000000094000000160000000b07f80010ff0000001b00000009c0000000e0000000707f80010ff000000370000001180000001c0000000e07f80010ff0000004d800000144000000200000001007f80010ff0000005e00000011c0000001a0000000d07f80010ff0000006b0000000b4000000120000000907f80020ff0000001b0000000b8000000060000000307f80020ff0000003700000014c000000100000000807f80020ff0000004d800000198000000140000000a07f80010ff0000005e00000019c000000140000000a07f80010ff0000006b000000158000000100000000807f80020ff000000760000000cc000000080000000407f80020ff00000037000000180000000000000000007f80020ff0000004d8000001dc000000000000000007f80020ff0000005e000000200000000000000000007f80010ff0000006b0000001e8000000000000000007f80020ff00000076000000190000000000000000007f80020ff0000001b000000040000000180000000c07f80020ff00000037000000040000000180000000c07f80020ff0000004d800000000000000000000000007f800b0ff0000001b0000000600000001c0000000e07f80010ff0000003700000008c000000280000001407f80020ff0000004d8000000680000001e0000000f07f80010ff0000005e000000000000000000000000007f80080ff0000001b0000000840000001e0000000f07f80020ff000000370000000d8000000300000001807f80010ff0000004d8000000d8000000300000001807f80010ff0000005e000000094000000220000001107f80020ff0000006b000000000000000000000000007f80060ff00000000000000000000000000000000007f80360ff0000001b00000009c000000180000000c07f80020ff000000370000001180000002e0000001707f80010ff0000004d800000144000000360000001b07f80010ff0000005e00000011c0000002e0000001707f80010ff0000006b0000000b40000001e0000000f07f80020ff00000076000000000000000000000000007f80080ff0000001b0000000b8000000140000000a07f80020ff0000003700000014c000000260000001307f80020ff0000004d800000198000000300000001807f80010ff0000005e00000019c000000300000001807f80010ff0000006b000000158000000260000001307f80010ff000000760000000cc000000180000000c07f80020ff00000037000000180000000140000000a07f80020ff0000004d8000001dc0000001c0000000e07f80010ff0000005e0000002000000001e0000000f07f80020ff0000006b0000001e80000001c0000000e07f80010ff00000076000000190000000160000000b07f80020ff0000004d800000224000000000000000007f80010ff0000005e000000250000000000000000007f80010ff0000006b000000258000000000000000007f80010ff00000076000000230000000000000000007f8001
def indices1_14 : ℕ := 0x1501501501505205201501506b06b03b03b01506a06a06906901f01f01501501505205201506b03b03b01501506a06a06901f01f01506806806706706601b01501501505205201506b03b01506a06901f01506806706601b01b01506506506406306206201601501501501505205201506103b01506005f01f01505e05d05c01b01501505b05a05905801601601501505705605505405305300f00f01501505205201505105103b03b01505004f01f01504e04d04c01b01504b04a04904801601501504704704604504404304300f00f04204204104003f03e03d03d01501503c03c03b03b01501503a03a03901f01f01503803703601b01b01501503503403303201601501503103002f02e02d02d00f00f02c02c02b02b02a02902802802702702602602502502402302302202201502102102002001f01f01501e01d01d01c01b01501a01a01901801701701601501501401401301201101001000f00f00e00e00d00d00c00b00a009009008008007006006005004004003002001000
theorem valid1_14 : checkProfile 1 {1,2,3} 108 data1_14 indices1_14 = true := by
  decide +kernel

def data1_15 : ℕ := 0xff0000001b000000018000000000000000000000040ff0000001b000000040000000000000000000000050ff00000037000000040000000000000000000000040ff0000001b000000060000000000000000000000030ff0000003700000008c000000000000000000000030ff0000004d800000068000000000000000000000020ff0000001b000000084000000000000000000000020ff000000370000000d8000000000000000000000010ff0000004d8000000d8000000000000000000000010ff0000005e000000094000000000000000000000020ff0000001b000000018000000040000000000000010ff0000001b000000040000000040000000000000010ff00000037000000040000000040000000000000010ff0000001b000000060000000040000000000000010ff0000003700000008c000000040000000000000010ff0000004d800000068000000040000000000000010ff0000001b000000084000000020000000000000010ff000000370000000d8000000040000000000000010ff0000004d8000000d8000000040000000000000010ff0000005e000000094000000040000000000000010ff0000001b00000009c000000000000000000000010ff00000037000000118000000000000000000000010ff0000004d800000144000000000000000000000010ff0000005e00000011c000000000000000000000010ff0000006b0000000b4000000000000000000000020ff0000001b0000000000000000000000000000000a0ff0000001b000000018000000060000000000000020ff0000001b0000000400000000c0000000000000010ff000000370000000400000000c0000000000000010ff0000001b0000000600000000a0000000000000010ff0000003700000008c0000000e0000000000000010ff0000004d8000000680000000c0000000000000010ff0000001b0000000840000000a0000000000000010ff000000370000000d8000000100000000000000010ff0000004d8000000d80000000e0000000000000010ff0000005e0000000940000000c0000000000000010ff0000001b00000009c000000040000000000000020ff000000370000001180000000a0000000000000010ff0000004d8000001440000000c0000000000000010ff0000005e00000011c0000000a0000000000000010ff0000006b0000000b4000000060000000000000020ff0000001b0000000b8000000000000000000000020ff0000003700000014c000000000000000000000010ff0000004d800000198000000000000000000000010ff0000005e00000019c000000000000000000000010ff0000006b000000158000000000000000000000010ff000000760000000cc000000000000000000000020ff0000001b000000018000000080000000000000020ff000000370000000000000000000000000000000a0ff0000001b000000040000000120000000000000020ff00000037000000040000000120000000000000010ff0000001b000000060000000140000000000000010ff0000003700000008c0000001c0000000000000010ff0000004d800000068000000160000000000000010ff0000001b000000084000000120000000000000010ff000000370000000d80000001e0000000000000010ff0000004d8000000d80000001e0000000000000010ff0000005e000000094000000160000000000000010ff0000001b00000009c0000000e0000000000000010ff000000370000001180000001c0000000000000010ff0000004d800000144000000200000000000000010ff0000005e00000011c0000001a0000000000000010ff0000006b0000000b4000000120000000000000020ff0000001b0000000b8000000060000000000000020ff0000003700000014c000000100000000000000020ff0000004d800000198000000140000000000000010ff0000005e00000019c000000140000000000000010ff0000006b000000158000000100000000000000020ff000000760000000cc000000080000000000000020ff00000037000000180000000000000000000000020ff0000004d8000001dc000000000000000000000020ff0000005e000000200000000000000000000000010ff0000006b0000001e8000000000000000000000020ff00000076000000190000000000000000000000020ff0000001b000000040000000180000000000000020ff00000037000000040000000180000000000000020ff0000004d8000000000000000000000000000000b0ff0000001b0000000600000001c0000000000000010ff0000003700000008c000000280000000000000020ff0000004d8000000680000001e0000000000000010ff0000005e000000000000000000000000000000080ff0000001b0000000840000001e0000000000000020ff000000370000000d8000000300000000000000010ff0000004d8000000d8000000300000000000000010ff0000005e000000094000000220000000000000020ff0000006b000000000000000000000000000000060ff00000000000000000000000000000000000000360ff0000001b00000009c000000180000000000000020ff000000370000001180000002e0000000000000010ff0000004d800000144000000360000000000000010ff0000005e00000011c0000002e0000000000000010ff0000006b0000000b40000001e0000000000000020ff00000076000000000000000000000000000000080ff0000001b0000000b8000000140000000000000020ff0000003700000014c000000260000000000000020ff0000004d800000198000000300000000000000010ff0000005e00000019c000000300000000000000010ff0000006b000000158000000260000000000000010ff000000760000000cc000000180000000000000020ff00000037000000180000000140000000000000020ff0000004d8000001dc0000001c0000000000000010ff0000005e0000002000000001e0000000000000020ff0000006b0000001e80000001c0000000000000010ff00000076000000190000000160000000000000020ff0000004d800000224000000000000000000000010ff0000005e000000250000000000000000000000010ff0000006b000000258000000000000000000000010ff0000007600000023000000000000000000000001
def indices1_15 : ℕ := 0x1501501501505205201501506b06b03b03b01506a06a06906901f01f01501501505205201506b03b03b01501506a06a06901f01f01506806806706706601b01501501505205201506b03b01506a06901f01506806706601b01b01506506506406306206201601501501501505205201506103b01506005f01f01505e05d05c01b01501505b05a05905801601601501505705605505405305300f00f01501505205201505105103b03b01505004f01f01504e04d04c01b01504b04a04904801601501504704704604504404304300f00f04204204104003f03e03d03d01501503c03c03b03b01501503a03a03901f01f01503803703601b01b01501503503403303201601501503103002f02e02d02d00f00f02c02c02b02b02a02902802802702702602602502502402302302202201502102102002001f01f01501e01d01d01c01b01501a01a01901801701701601501501401401301201101001000f00f00e00e00d00d00c00b00a009009008008007006006005004004003002001000
theorem valid1_15 : checkProfile 1 {0,1,2,3} 108 data1_15 indices1_15 = true := by
  decide +kernel

def data2_0 : ℕ := 0x5a5000002d282d28169443bc0b4a4f0605a554ab5a5
def indices2_0 : ℕ := 0x0
theorem valid2_0 : checkProfile 2 ∅ 1 data2_0 indices2_0 = true := by
  decide +kernel

def data2_1 : ℕ := 0x5a5000002d282d28169443bc0b4a4f06056b25ed03a5a5000002d282d28169443bc0b4a4f06051a23b60515a5000002d282d28169443bc0b4a4f0604ae20c206c5a5000002d282d28169443bc0b4a4f0604231cf508b5a5000002d282d28169443bc0b4a4f060376183a0ad5a5000002d282d28169443bc0b4a4f0602ad12bb0c95a5000002d282d28169443bc0b4a4f0601d20cbe0db5a5000002d282d28169443bc0b4a4f0600eb066d0e75a5000002d282d28169443bc0b4a4f06000000000eb
def indices2_1 : ℕ := 0x8008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem valid2_1 : checkProfile 2 {0} 9 data2_1 indices2_1 = true := by
  decide +kernel

def data2_2 : ℕ := 0x5a5000002d282d28169443bc0ad4207c056a3d6603b5a5000002d282d28169443bc0a341e9c051a3c760505a5000002d282d28169443bc095a1c0e04ad3b2f06d5a5000002d282d28169443bc084618d20423399108a5a5000002d282d28169443bc06ea14be037537870ae5a5000002d282d28169443bc0558100802ac352c0c95a5000002d282d28169443bc03a20ae601d1329b0db5a5000002d282d28169443bc01d4057c00ea2fe60e75a5000002d282d28169443bc0000000000002d280ea
def indices2_2 : ℕ := 0x4004004004003003003003003003003003002002002002002002002002002002002002001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000005005005005004004004004004004004004003003003003003003003003003003003002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000006006006006005005005005005005005005004004004004004004004004004004004003003003003003003003003003003003003003003003003002002002002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000007007007007006006006006006006006006005005005005005005005005005005005004004004004004004004004004004004004004004004004003003003003003003003003003003003003003003003003003003003002002002002002002002002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008008008008007007007007007007007006006006006006006006006006006006006005005005005005005005005005005005005005005005004004004004004004004004004004004004004004004004004004004004003003003003003003003003003003003003003003003003003003003003003003003002002002002002002002002002002002002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008008008008008008008008007007007007007007007007007007007006006006006006006006006006006006006006006006006005005005005005005005005005005005005005005005005005005005004004004004004004004004004004004004004004004004004004004004004004004003003003003003003003003003003003003003003003003003003003003003003003003003003003002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008008008008008008008008008008008007007007007007007007007007007007007007007007007006006006006006006006006006006006006006006006006006006006005005005005005005005005005005005005005005005005005005005005005005005004004004004004004004004004004004004004004004004004004004004004004004004004004004003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000008008008008008008008008008008008008008008008008007007007007007007007007007007007007007007007007007007007006006006006006006006006006006006006006006006006006006006006006006006005005005005005005005005005005005005005005005005005005005005005005005005005005005004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000008008008008008008008008008008008008008008008008008008008008007007007007007007007007007007007007007007007007007007007007007007007006006006006006006006006006006006006006006006006006006006006006006006006006006006005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003002002002002002002002002002002002002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000
theorem valid2_2 : checkProfile 2 {1} 9 data2_2 indices2_2 = true := by
  decide +kernel

def data2_3 : ℕ := 0x5a5000002d282d28169443bc06ea14be033f09bd0045a5000002d282d28169443bc05581008027e077a0085a5000002d282d28169443bc03a20ae601af050d00c5a5000002d282d28169443bc01d4057c00d7028500f5a5000002d282d28169443bc084618d2039c0ad40045a5000002d282d28169443bc06ea14be02fa08ee0085a5000002d282d28169443bc05581008024406cc00b5a5000002d282d28169443bc03a20ae60185048f0105a5000002d282d28169443bc01d4057c00c002400135a5000002d282d28169443bc095a1c0e03ba0b2e0045a5000002d282d28169443bc084618d2033c09b40085a5000002d282d28169443bc06ea14be02a507ef00b5a5000002d282d28169443bc0558100801ff05fd0105a5000002d282d28169443bc03a20ae6015303f90135a5000002d282d28169443bc01d4057c00a501ef0175a5000002d282d28169443bc0a341e9c039c0ad40045a5000002d282d28169443bc095a1c0e033b09b10085a5000002d282d28169443bc084618d202c8085800b5a5000002d282d28169443bc06ea14be024106c30105a5000002d282d28169443bc0558100801ae050a0135a5000002d282d28169443bc03a20ae60119034b0175a5000002d282d28169443bc01d4057c0086019201b5a5000002d282d28169443bc0ad4207c033f09bd0045a5000002d282d28169443bc0a341e9c02fa08ee0075a5000002d282d28169443bc095a1c0e02a507ef00c5a5000002d282d28169443bc084618d2024106c300f5a5000002d282d28169443bc06ea14be01ce056a0145a5000002d282d28169443bc05581008015203f60175a5000002d282d28169443bc03a20ae600d8028801b5a5000002d282d28169443bc01d4057c0064012c01f5a5000002d282d28169443bc0ad4207c027e077a0085a5000002d282d28169443bc0a341e9c024406cc00b5a5000002d282d28169443bc095a1c0e01ff05fd0105a5000002d282d28169443bc084618d201ae050a0135a5000002d282d28169443bc06ea14be015203f60175a5000002d282d28169443bc0558100800f102d301b5a5000002d282d28169443bc03a20ae6009601c201f5a5000002d282d28169443bc01d4057c004500cf0235a5000002d282d28169443bc0ad4207c01ae050a00b5a5000002d282d28169443bc0a341e9c0184048c0105a5000002d282d28169443bc095a1c0e015203f60135a5000002d282d28169443bc084618d2011803480175a5000002d282d28169443bc06ea14be00d7028501b5a5000002d282d28169443bc05581008009501bf01f5a5000002d282d28169443bc03a20ae6005c01140225a5000002d282d28169443bc01d4057c002a007e01f5a5000002d282d28169443bc0ad4207c00d702850105a5000002d282d28169443bc0a341e9c00c002400135a5000002d282d28169443bc095a1c0e00a501ef0175a5000002d282d28169443bc084618d20086019201b5a5000002d282d28169443bc06ea14be0064012c01f5a5000002d282d28169443bc05581008004500cf0235a5000002d282d28169443bc03a20ae6002a007e01e5a5000002d282d28169443bc01d4057c0013003901b5a5000002d282d28169443bc0ad4207c000000000145a5000002d282d28169443bc0a341e9c000000000175a5000002d282d28169443bc095a1c0e0000000001b5a5000002d282d28169443bc084618d20000000001f5a5000002d282d28169443bc06ea14be000000000225a5000002d282d28169443bc055810080000000001f5a5000002d282d28169443bc03a20ae60000000001b5a5000002d282d28169443bc01d4057c000000000175a5000002d282d28169443bc00000000000000000ea
def indices2_3 : ℕ := 0x3e03e03e03e03d03d03d03d03d03d03d03d03c03c03c03c03c03c03c03c03c03c03c03c03b03b03b03b03b03b03b03b03b03b03b03b03b03b03b00000000000000000000000000000000000000000000000000000000003a03a03a03a03903903903903903903903903803803803803803803803803803803803703703703703703703703703703703703703703703703703603603603603603603603603603603603603603603603603603603600000000000000000000000000000000000000000000000000000000000000000000003503503503503403403403403403403403403303303303303303303303303303303303203203203203203203203203203203203203203203203203103103103103103103103103103103103103103103103103103103103003003003003003003003003003003003003003003003003003003003003003003000000000000000000000000000000000000000000000000000000000000000000000000000000000002f02f02f02f02e02e02e02e02e02e02e02e02d02d02d02d02d02d02d02d02d02d02d02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02a02a02a02a02a02a02a02a02a02a02a02a02a02a02a02a02a02a02a02a02a02a02a02902902902902902902902902902902902902902902902902902902902902902902902902902902900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002802802802802702702702702702702702602602602602602602602602602602602602502502502502502502502502502502502502502502502402402402402402402402402402402402402402402402402402402402402302302302302302302302302302302302302302302302302302302302302302302302202202202202202202202202202202202202202202202202202202202202202202202202202202202102102102102102102102102102102102102102102102102102102102102102102102102102102102102102102100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002002002002002002002002001f01f01f01f01f01f01f01f01f01f01f01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01901901901901901901901901901901901901901901901901901901901901901901901901901901901901901901901901901901900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001801801801801801801801801801801801701701701701701701701701701701701701701701701701601601601601601601601601601601601601601601601601601601601501501501501501501501501501501501501501501501501501501501501501501501401401401401401401401401401401401401401401401401401401401401401401401401401401401301301301301301301301301301301301301301301301301301301301301301301301301301301301301301301301201201201201201201201201201201201201201201201201201201201201201201201201201201201201201201201201201201101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101100000000000000000000000000000000000000000000000000000000000000000000000000000000001001001001001001001001001001001001001001001001000f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a009009009009009009009009009009009009009009009009009009009009009009009009009009009000000000000000000000000000000000000000000000000000000000000000000000008008008008008008008008008008008008008008008008008008008008007007007007007007007007007007007007007007007007007007007007007007007006006006006006006006006006006006006006006006006006006006006006006006006006006006005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003002002002002002002002002002002002002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000
theorem valid2_3 : checkProfile 2 {0,1} 63 data2_3 indices2_3 = true := by
  decide +kernel

def data2_4 : ℕ := 0x5a5000002d282d280000000000002d28000043bc0ef5a5000002d282d2803bc03bc01de2f0600ef44ab0e85a5000002d282d28075c075c03ae30d601d745930dc5a5000002d282d280acc0acc0566328e02b3466f0c35a5000002d282d2815b015b00ad83800056c49280395a5000002d282d28146814680a34375c051a48d60525a5000002d282d2812b012b00958368004ac486806e5a5000002d282d281080108008403568042047dc08c5a5000002d282d280dd80dd806ec3414037647320aa
def indices2_4 : ℕ := 0x8008008008007007007007008008008008006006006006007007007007008008008008005005005006006006006007007007007008008008008000000000000005005005005006006006006007007007008008008008008008008008007007007007008008008008006006006006007007007007008008008005005005005006006006006007007007007008008008008000000000000005005005005006006006007007007007008008008008001001001001000000000000005005005005006006006006007007007008008008008008008008008007007007007008008008008006006006006007007007008008008008005005005005006006006006007007007007008008008008000000000000005005005006006006006007007007007008008008008001001001001000000000000005005005005006006006007007007007008008008008002002002002001001001001000000000000005005005005006006006007007007007008008008008008008008008007007007007008008008008006006006006007007007008008008008005005005005006006006006007007007007008008008008000000000005005005005006006006006007007007007008008008008001001001001000000000000005005005006006006006007007007007008008008008002002002002001001001001000000000000005005005006006006006007007007007008008008008003003003003002002002002001001001001000000000005005005005006006006006007007007007008008008008008008008008007007007007008008008006006006006007007007007008008008008005005005005006006006006007007007007008008008000000000000005005005005006006006006007007007007008008008008001001001000000000000005005005005006006006006007007007007008008008008002002002002001001001000000000000005005005005006006006006007007007007008008008008003003003003002002002001001001001000000000000005005005005006006006006007007007007008008008008004004004003003003003002002002002001001001001000000000000005005005005006006006006007007007008008008008007007007007008008008008006006006006007007007007008008008005005005005006006006006007007007007008008008008000000000000005005005005006006006007007007007008008008008001001001001000000000000005005005005006006006006007007007008008008008002002002002001001001001000000000000005005005005006006006006007007007008008008008003003003003002002002002001001001001000000000000005005005005006006006007007007007008008008008004004004004003003003003002002002002001001001001000000000005005005005006006006006007007007007008008008008004004004004003003003002002002002001001001001000000000000005005005005006006006006007007007007006006006007007007007008008008008005005005005006006006006007007007007008008008008000000000005005005005006006006006007007007007008008008008001001001001000000000000005005005006006006006007007007007008008008008002002002002001001001001000000000000005005005006006006006007007007007008008008008003003003003002002002002001001001000000000000005005005005006006006006007007007007008008008008004004004004003003003002002002002001001001001000000000000005005005005006006006006007007007007008008008004004004004003003003003002002002002001001001001000000000000005005005005006006006007007007007004004004004003003003003002002002002001001001001000000000000005005005006006006006005005005005006006006006007007007007008008008008000000000000005005005006006006006007007007007008008008008001001001001000000000000005005005006006006006007007007007008008008008002002002002001001001001000000000000005005005006006006006007007007007008008008008003003003003002002002002001001001001000000000005005005005006006006006007007007007008008008008004004004004003003003003002002002001001001001000000000000005005005005006006006006007007007007008008008008004004004003003003003002002002002001001001001000000000000005005005005006006006007007007007004004004004003003003003002002002002001001001001000000000000005005005006006006006004004004004003003003003002002002002001001001001000000000000005005005000000000000005005005005006006006006007007007007008008008008001001001001000000000005005005005006006006006007007007007008008008008002002002002001001001001000000000005005005005006006006006007007007007008008008008003003003003002002002002001001001000000000000005005005005006006006006007007007007008008008008004004004003003003003002002002002001001001001000000000000005005005005006006006006007007007008008008008004004004004003003003003002002002002001001001001000000000000005005005006006006006007007007007004004004004003003003003002002002002001001001001000000000005005005005006006006006004004004004003003003003002002002002001001001001000000000005005005005004004004004003003003003002002002002001001001001000000000
theorem valid2_4 : checkProfile 2 {2} 9 data2_4 indices2_4 = true := by
  decide +kernel

def data2_5 : ℕ := 0x5a5000002d282d280dd80dd806ec3414034018ec0045a5000002d282d280acc0acc0566328e028418300075a5000002d282d28075c075c03ae30d601b4176000c5a5000002d282d2803bc03bc01de2f0600db168700f5a5000002d282d280000000000002d28000015ac0145a5000002d282d281080108008403568039918010045a5000002d282d280dd80dd806ec341402fb17630085a5000002d282d280acc0acc0566328e024b16b300c5a5000002d282d28075c075c03ae30d6018a15f200f5a5000002d282d2803bc03bc01de2f0600c4152c0135a5000002d282d280000000000002d28000014680175a5000002d282d2812b012b00958368003b916710045a5000002d282d281080108008403568033915f10085a5000002d282d280dd80dd806ec341402a7155f00c5a5000002d282d280acc0acc0566328e020614be00f5a5000002d282d28075c075c03ae30d60157140f0125a5000002d282d2803bc03bc01de2f0600a813600175a5000002d282d280000000000002d28000012b801c5a5000002d282d28146814680a34375c039c14280045a5000002d282d2812b012b009583680033a13c60085a5000002d282d28108010800840356802c6135200c5a5000002d282d280dd80dd806ec3414024212ce00e5a5000002d282d280acc0acc0566328e01b3123f0125a5000002d282d28075c075c03ae30d6011c11a80185a5000002d282d2803bc03bc01de2f060088111401b5a5000002d282d280000000000002d280000108c0205a5000002d282d2815b015b00ad83800034011180035a5000002d282d28146814680a34375c02fa10d20085a5000002d282d2812b012b00958368002a3107b00b5a5000002d282d281080108008403568023d101500e5a5000002d282d280dd80dd806ec341401cd0fa50145a5000002d282d280acc0acc0566328e01560f2e0185a5000002d282d28075c075c03ae30d600db0eb301c5a5000002d282d2803bc03bc01de2f0600660e3e01f5a5000002d282d280000000000002d2800000dd80225a5000002d282d280000000000002d2800000ab401f5a5000002d282d2815b015b00ad83800027f0d330085a5000002d282d28146814680a34375c02440cf800b5a5000002d282d2812b012b00958368001fd0cb10105a5000002d282d28108010800840356801ab0c5f0145a5000002d282d280dd80dd806ec341401520c060175a5000002d282d280acc0acc0566328e00f70bab01c5a5000002d282d28075c075c03ae30d6009a0b4e01e5a5000002d282d2803bc03bc01de2f0600470afb0225a5000002d282d280000000000002d280000074801b5a5000002d282d2803bc03bc01de2f06002c07740205a5000002d282d2815b015b00ad8380001b008f800c5a5000002d282d28146814680a34375c018408cc00f5a5000002d282d2812b012b009583680015108990145a5000002d282d2810801080084035680116085e0175a5000002d282d280dd80dd806ec341400d8082001b5a5000002d282d280acc0acc0566328e009a07e201d5a5000002d282d28075c075c03ae30d6005f07a70225a5000002d282d280000000000002d28000003ac0185a5000002d282d2803bc03bc01de2f06001403c001c5a5000002d282d28075c075c03ae30d6002b03d701f5a5000002d282d2815b015b00ad8380000d8048400f5a5000002d282d28146814680a34375c00c0046c0145a5000002d282d2812b012b00958368000a404500175a5000002d282d2810801080084035680085043101c5a5000002d282d280dd80dd806ec34140066041201f5a5000002d282d280acc0acc0566328e004703f301f5a5000002d282d280000000000002d28000000000145a5000002d282d2803bc03bc01de2f06000000000175a5000002d282d28075c075c03ae30d60000000001c5a5000002d282d280acc0acc0566328e0000000001f5a5000002d282d2815b015b00ad83800000000000135a5000002d282d28146814680a34375c000000000185a5000002d282d2812b012b0095836800000000001c5a5000002d282d2810801080084035680000000001f5a5000002d282d280dd80dd806ec34140000000001f
def indices2_5 : ℕ := 0x4204204204204304304304304204204204204404404404404304304304304204204204204504504504404404404404304304304304204204204204604604604604504504504504404404404404304304304204204204203c03c03c03c03d03d03d03d03c03c03c03c03e03e03e03e03d03d03d03d03c03c03c03f03f03f03f03e03e03e03e03d03d03d03d03c03c03c03c04004004004003f03f03f03f03e03e03e03d03d03d03d03c03c03c03c04104104104104004004004003f03f03f03f03e03e03e03e03d03d03d03c03c03c03c03503503503503603603603603503503503503703703703703603603603503503503503803803803803703703703703603603603603503503503503903903903903803803803703703703703603603603603503503503503a03a03a03a03903903903903803803803803703703703603603603603503503503503b03b03b03b03a03a03a03a03903903903903803803803803703703703603603603603503503503502d02d02d02d02e02e02e02e02d02d02d02d02f02f02f02f02e02e02e02d02d02d02d03003003003002f02f02f02f02e02e02e02e02d02d02d02d03103103103003003003002f02f02f02f02e02e02e02e02d02d02d02d03203203203203103103103103003003002f02f02f02f02e02e02e02e02d02d02d02d03303303303303203203203203103103103103003003002f02f02f02f02e02e02e02e02d02d02d02d03403403403403303303303303203203203203103103103003003003002f02f02f02f02e02e02e02e02d02d02d02d02402402402402502502502502402402402602602602602502502502502402402402402702702702702602602602602502502502502402402402802802802802702702702702602602602602502502502502402402402402902902902802802802802702702702702602602602602502502502502402402402402a02a02a02a02902902902802802802802702702702702602602602602502502502502402402402402b02b02b02b02a02a02a02902902902902802802802802702702702702602602602602502502502502402402402402c02c02c02b02b02b02b02a02a02a02a02902902902902802802802802702702702702602602602602502502502402402402401b01b01b01b02302302302301c01c01c01c01b01b01b01b02302302301d01d01d01d01c01c01c01c01b01b01b01b02302302302301e01e01e01e01d01d01d01d01c01c01c01b01b01b01b02302302302301f01f01f01f01e01e01e01e01d01d01d01d01c01c01c01c01b01b01b02302302302302002002002001f01f01f01f01e01e01e01e01d01d01d01d01c01c01c01c01b01b01b02302302302302102102102102002002002001f01f01f01f01e01e01e01e01d01d01d01d01c01c01c01b01b01b01b02302302302302202202202202102102102102002002002001f01f01f01f01e01e01e01d01d01d01d01c01c01c01c01b01b01b01b02302302302302202202202202102102102002002002001f01f01f01f01e01e01e01e01d01d01d01d01c01c01c01c01b01b01b01b01201201201901901901901a01a01a01a01301301301301201201201201901901901901a01a01a01a01401401401301301301301201201201201901901901901a01a01a01a01501501501501401401401401301301301201201201201901901901901a01a01a01a01601601601601501501501501401401401401301301301201201201201901901901901a01a01a01a01701701701701601601601601501501501401401401401301301301301201201201201901901901901a01a01a01a01801801801801701701701601601601601501501501501401401401401301301301301201201201201901901901901a01a01a01801801801801701701701701601601601601501501501501401401401401301301301301201201201901901901901801801801801701701701701601601601601501501501501401401401401301301301201201201200900900900900f00f00f00f01001001001001101101101100a00a00a00a00900900900f00f00f00f01001001001001101101101100b00b00b00b00a00a00a00a00900900900f00f00f00f01001001001001101101101100c00c00c00c00b00b00b00b00a00a00a00a00900900900f00f00f00f01001001001001101101101100d00d00d00d00c00c00c00c00b00b00b00b00a00a00a00900900900900f00f00f00f01001001001001101101101100e00e00e00e00d00d00d00d00c00c00c00b00b00b00b00a00a00a00a00900900900900f00f00f00f01001001001001101101101100e00e00e00d00d00d00d00c00c00c00c00b00b00b00b00a00a00a00a00900900900900f00f00f01001001001000e00e00e00e00d00d00d00d00c00c00c00c00b00b00b00b00a00a00a00a00900900900f00f00f00f00e00e00e00e00d00d00d00d00c00c00c00c00b00b00b00b00a00a00a00a009009009000000000000005005005005006006006006007007007007008008008008001001001001000000000005005005005006006006006007007007007008008008008002002002002001001001001000000000005005005005006006006006007007007007008008008008003003003003002002002002001001001000000000000005005005005006006006006007007007007008008008008004004004003003003003002002002002001001001001000000000000005005005005006006006006007007007008008008008004004004004003003003003002002002002001001001001000000000000005005005006006006006007007007007004004004004003003003003002002002002001001001001000000000005005005005006006006006004004004004003003003003002002002002001001001001000000000005005005005004004004004003003003003002002002002001001001001000000000
theorem valid2_5 : checkProfile 2 {0,2} 71 data2_5 indices2_5 = true := by
  decide +kernel

def data2_6 : ℕ := 0x5a5000002d282d2803bc03bc0000000000002d280155a5000002d282d2803bc03bc0028002800142d3c01c5a5000002d282d28075c075c0000000000002d2801b5a5000002d282d2803bc03bc00580058002c2d540205a5000002d282d28075c075c0052005200292d5101d5a5000002d282d280acc0acc0000000000002d2801e5a5000002d282d280dd80dd8067e067e033f30670045a5000002d282d280acc0acc0508050802842fac0085a5000002d282d28075c075c0366036601b32edb00b5a5000002d282d2803bc03bc01b601b600db2e030105a5000002d282d281080108007320732039930c10045a5000002d282d280dd80dd805f405f402fa30220075a5000002d282d280acc0acc04940494024a2f7200b5a5000002d282d28075c075c0312031201892eb10105a5000002d282d2803bc03bc018a018a00c52ded0145a5000002d282d2812b012b00770077003b830e00045a5000002d282d281080108006700670033830600085a5000002d282d280dd80dd80546054602a32fcb00a5a5000002d282d280acc0acc0404040402022f2a00f5a5000002d282d28075c075c02aa02aa01552e7d0145a5000002d282d2803bc03bc0152015200a92dd10185a5000002d282d281468146807380738039c30c40045a5000002d282d2812b012b006740674033a30620085a5000002d282d2810801080058a058a02c52fed00b5a5000002d282d280dd80dd80480048002402f680105a5000002d282d280acc0acc0362036201b12ed90125a5000002d282d28075c075c02360236011b2e430175a5000002d282d2803bc03bc01140114008a2db201b5a5000002d282d2815b015b0067e067e033f30670035a5000002d282d281468146805f205f202f930210085a5000002d282d2812b012b00546054602a32fcb00c5a5000002d282d2810801080047c047c023e2f660105a5000002d282d280dd80dd80398039801cc2ef40135a5000002d282d280acc0acc02a802a801542e7c0175a5000002d282d28075c075c01b401b400da2e0201c5a5000002d282d2803bc03bc00cc00cc00662d8e01d5a5000002d282d28000000000000000000002d280ef5a5000002d282d2815b015b004fc04fc027e2fa60085a5000002d282d28146814680488048802442f6c00c5a5000002d282d2812b012b003fa03fa01fd2f2500f5a5000002d282d28108010800354035401aa2ed20125a5000002d282d280dd80dd8029e029e014f2e770175a5000002d282d280acc0acc01e401e400f22e1a01b5a5000002d282d28075c075c0130013000982dc00205a5000002d282d2803bc03bc008e008e00472d6f0235a5000002d282d2815b015b0035c035c01ae2ed600b5a5000002d282d28146814680306030601832eab00f5a5000002d282d2812b012b002a002a001502e780145a5000002d282d28108010800228022801142e3c0175a5000002d282d280dd80dd801a801a800d42dfc01b5a5000002d282d280acc0acc012a012a00952dbd01e5a5000002d282d28075c075c00ba00ba005d2d850225a5000002d282d2815b015b001ae01ae00d72dff0105a5000002d282d28146814680180018000c02de80145a5000002d282d2812b012b00148014800a42dcc0175a5000002d282d28108010800108010800842dac01c5a5000002d282d280dd80dd800c400c400622d8a01e5a5000002d282d280acc0acc0088008800442d6c0215a5000002d282d2815b015b00000000000002d280135a5000002d282d28146814680000000000002d280175a5000002d282d2812b012b00000000000002d2801c5a5000002d282d28108010800000000000002d280205a5000002d282d280dd80dd80000000000002d28022
def indices2_6 : ℕ := 0x1a01a01a01a01201201201201a01a01a01a00b00b00b00b03b03b03b03b01a01a01a01a00500500503a03a03a03a03d03d03d03d01a01a01a01a00000000000003903903903903c03c03c03c03e03e03e01a01a01a01a01a01a01a01a01b01b01b01b01a01a01a01a01301301301301201201201201a01a01a00c00c00c00c00b00b00b00b03b03b03b03b01a01a01a01a00600600600600500500500503a03a03a03d03d03d03d01a01a01a01a00100100100100000000000003903903903903c03c03c03c03e03e03e01a01a01a01a01a01a01a01a02302302302301a01a01a01a01c01c01c01c01b01b01b01a01a01a01a01401401401401301301301301201201201201a01a01a01a00d00d00d00d00c00c00c00b00b00b00b03b03b03b03b01a01a01a01a00700700700700600600600600500500500503a03a03a03d03d03d03d01a01a01a01a00200200200200100100100100000000000003903903903903c03c03c03e03e03e03e01a01a01a01a01a01a01a01a02a02a02a02a01a01a01a01a02402402402402302302301a01a01a01a01d01d01d01d01c01c01c01c01b01b01b01b01a01a01a01a01501501501401401401401301301301301201201201201a01a01a01a00e00e00e00e00d00d00d00d00c00c00c00b00b00b00b03b03b03b03b01a01a01a01a00800800800800700700700700600600600600500500503a03a03a03a03d03d03d03d01a01a01a01a00300300300300200200200200100100100100000000003903903903903c03c03c03c03e03e03e03e01a01a01a01a01a01a01a01a03003003003001a01a01a02b02b02b02b02a02a02a02a01a01a01a01a02502502502502402402402402302302302301a01a01a01e01e01e01e01d01d01d01d01c01c01c01c01b01b01b01b01a01a01a01a01601601601501501501501401401401401301301301301201201201201a01a01a01a00f00f00f00f00e00e00e00d00d00d00d00c00c00c00c00b00b00b00b03b03b03b03b01a01a01a01a00900900900900800800800700700700700600600600600500500500503a03a03a03a03d03d03d03d01a01a01a01a00400400400300300300300200200200200100100100100000000000003903903903903c03c03c03c03e03e03e01a01a01a01a03503503503501a01a01a01a03103103103103003003003001a01a01a02c02c02c02c02b02b02b02b02a02a02a02a01a01a01a01a02602602602602502502502502402402402302302302301a01a01a01a01f01f01f01f01e01e01e01e01d01d01d01d01c01c01c01c01b01b01b01a01a01a01a01701701701701601601601601501501501501401401401401301301301301201201201a01a01a01a01001001001000f00f00f00f00e00e00e00e00d00d00d00d00c00c00c00c00b00b00b03b03b03b03b01a01a01a01a00a00a00a00a00900900900900800800800800700700700700600600600500500500503a03a03a03a03d03d03d03d01a01a01a01a00400400400400300300300200200200200100100100100000000000003903903903903c03c03c03c03e03e03e03e03603603603503503503501a01a01a01a03203203203203103103103103003003003001a01a01a01a02d02d02d02c02c02c02c02b02b02b02b02a02a02a02a01a01a01a01a02702702702702602602602602502502502402402402402302302302301a01a01a01a02002002002001f01f01f01f01e01e01e01e01d01d01d01c01c01c01c01b01b01b01b01a01a01a01a01801801801801701701701701601601601501501501501401401401401301301301301201201201201a01a01a01a01101101101101001001000f00f00f00f00e00e00e00e00d00d00d00d00c00c00c00c00b00b00b00b03b03b03b03b01a01a01a00a00a00a00a00900900900900800800800800700700700700600600600600500500500503a03a03a03d03d03d03d00400400400400300300300300200200200200100100100100000000000003903903903c03c03c03c03703703703703603603603603503503503501a01a01a01a03303303303303203203203103103103103003003003001a01a01a01a02e02e02e02e02d02d02d02d02c02c02c02b02b02b02b02a02a02a02a01a01a01a01a02802802802802702702702702602602602602502502502402402402402302302302301a01a01a01a02102102102102002002002001f01f01f01f01e01e01e01d01d01d01d01c01c01c01c01b01b01b01b01a01a01a01a01901901901901801801801801701701701601601601601501501501501401401401401301301301301201201201201a01a01a01a01101101101001001001000f00f00f00f00e00e00e00e00d00d00d00d00c00c00c00c00b00b00b03b03b03b03b00a00a00a00a00900900900900800800800800700700700700600600600600500500503a03a03a03a00400400400400300300300300200200200200100100100100000000000003903903903803803803803703703703703603603603603503503503501a01a01a01a03403403403403303303303203203203203103103103103003003003001a01a01a01a02f02f02f02f02e02e02e02e02d02d02d02c02c02c02c02b02b02b02b02a02a02a02a01a01a01a01a02902902902902802802802802702702702602602602602502502502502402402402402302302302301a01a01a01a02202202202102102102102002002002001f01f01f01f01e01e01e01e01d01d01d01d01c01c01c01c01b01b01b01a01a01a01a01901901901901801801801801701701701701601601601601501501501501401401401301301301301201201201201101101101101001001001000f00f00f00f00e00e00e00e00d00d00d00c00c00c00c00b00b00b00b00a00a00a00a009009009009008008008008007007007007006006006005005005005004004004004003003003003002002002002001001001001000000000
theorem valid2_6 : checkProfile 2 {1,2} 63 data2_6 indices2_6 = true := by
  decide +kernel

def data2_7 : ℕ := 0x5a5000002d282d2803bc03bc008e008e003b003b0045a5000002d282d28075c075c00ba00ba004e004e0045a5000002d282d2803bc03bc00580058002400240045a5000002d282d280acc0acc00880088003900390035a5000002d282d28075c075c00520052002200220045a5000002d282d2803bc03bc00280028001000100045a5000002d282d2803bc03bc00cc00cc004700470045a5000002d282d28075c075c01300130006a006a0045a5000002d282d2803bc03bc008e008e002f002f0045a5000002d282d280acc0acc012a012a006800680045a5000002d282d28075c075c00ba00ba003f003f0045a5000002d282d2803bc03bc00580058001c001c0045a5000002d282d280dd80dd800c400c4004400440045a5000002d282d280acc0acc00880088002e002e0045a5000002d282d28075c075c00520052001b001b0035a5000002d282d2803bc03bc00280028000c000c0045a5000002d282d2803bc03bc01140114004f004f0045a5000002d282d28075c075c01b401b4007d007d0045a5000002d282d2803bc03bc00cc00cc003700370035a5000002d282d280acc0acc01e401e4008b008b0045a5000002d282d28075c075c01300130005200520045a5000002d282d2803bc03bc008e008e002300230045a5000002d282d280dd80dd801a801a8007a007a0045a5000002d282d280acc0acc012a012a005200520035a5000002d282d28075c075c00ba00ba002f002f0045a5000002d282d2803bc03bc00580058001400140045a5000002d282d281080108001080108004b004b0045a5000002d282d280dd80dd800c400c4003500350045a5000002d282d280acc0acc00880088002300230045a5000002d282d28075c075c00520052001300130035a5000002d282d2803bc03bc00280028000800080045a5000002d282d2803bc03bc01520152004e004e0045a5000002d282d28075c075c02360236008300830045a5000002d282d2803bc03bc01140114003b003b0035a5000002d282d280acc0acc02a802a8009e009e0045a5000002d282d28075c075c01b401b4005d005d0045a5000002d282d2803bc03bc00cc00cc002700270045a5000002d282d280dd80dd8029e029e009c009c0035a5000002d282d280acc0acc01e401e4006700670045a5000002d282d28075c075c01300130003a003a0045a5000002d282d2803bc03bc008e008e001700170045a5000002d282d281080108002280228008000800045a5000002d282d280dd80dd801a801a8005b005b0045a5000002d282d280acc0acc012a012a003a003a0035a5000002d282d28075c075c00ba00ba001f001f0045a5000002d282d2803bc03bc00580058000c000c0045a5000002d282d2812b012b001480148004c004c0045a5000002d282d281080108001080108003800380045a5000002d282d280dd80dd800c400c4002500250045a5000002d282d280acc0acc00880088001700170035a5000002d282d28075c075c00520052000b000b0045a5000002d282d2803bc03bc00280028000400040045a5000002d282d2803bc03bc018a018a004700470045a5000002d282d28075c075c02aa02aa007c007c0045a5000002d282d2803bc03bc01520152003700370045a5000002d282d280acc0acc03620362009d009d0045a5000002d282d28075c075c02360236005c005c0045a5000002d282d2803bc03bc01140114002700270045a5000002d282d280dd80dd80398039800a700a70045a5000002d282d280acc0acc02a802a8006f006f0045a5000002d282d28075c075c01b401b4003e003e0045a5000002d282d2803bc03bc00cc00cc001700170045a5000002d282d281080108003540354009900990035a5000002d282d280dd80dd8029e029e006d006d0045a5000002d282d280acc0acc01e401e4004400440045a5000002d282d28075c075c01300130002300230045a5000002d282d2803bc03bc008e008e000b000b0045a5000002d282d2812b012b002a002a0007900790045a5000002d282d281080108002280228005900590035a5000002d282d280dd80dd801a801a8003c003c0045a5000002d282d280acc0acc012a012a002300230045a5000002d282d28075c075c00ba00ba001000100045a5000002d282d2803bc03bc00580058000400040045a5000002d282d281468146801800180004500450045a5000002d282d2812b012b001480148003500350035a5000002d282d281080108001080108002500250045a5000002d282d280dd80dd800c400c4001600160045a5000002d282d280acc0acc00880088000c000c0045a5000002d282d28075c075c00520052000400040045a5000002d282d2803bc03bc01b601b6003b003b0045a5000002d282d28075c075c03120312006a006a0045a5000002d282d2803bc03bc018a018a002f002f0045a5000002d282d280acc0acc04040404008c008c0045a5000002d282d28075c075c02aa02aa005200520045a5000002d282d2803bc03bc01520152002300230045a5000002d282d280dd80dd804800480009b009b0045a5000002d282d280acc0acc03620362006800680045a5000002d282d28075c075c02360236003a003a0035a5000002d282d2803bc03bc01140114001700170045a5000002d282d2810801080047c047c009a009a0045a5000002d282d280dd80dd803980398006d006d0045a5000002d282d280acc0acc02a802a8004500450045a5000002d282d28075c075c01b401b4002300230045a5000002d282d2803bc03bc00cc00cc000b000b0035a5000002d282d2812b012b003fa03fa008700870045a5000002d282d281080108003540354006300630045a5000002d282d280dd80dd8029e029e004200420045a5000002d282d280acc0acc01e401e4002500250045a5000002d282d28075c075c01300130000f000f0045a5000002d282d2803bc03bc008e008e000300030035a5000002d282d281468146803060306006600660045a5000002d282d2812b012b002a002a0004e004e0045a5000002d282d281080108002280228003600360045a5000002d282d280dd80dd801a801a8002000200045a5000002d282d280acc0acc012a012a000f000f0045a5000002d282d28075c075c00ba00ba000400040035a5000002d282d2815b015b001ae01ae003900390045a5000002d282d281468146801800180002d002d0045a5000002d282d2812b012b001480148002100210045a5000002d282d281080108001080108001500150045a5000002d282d280dd80dd800c400c4000a000a0035a5000002d282d280acc0acc00880088000400040045a5000002d282d2803bc03bc00000000000000000155a5000002d282d28075c075c03660366004f004f0035a5000002d282d2803bc03bc01b601b6002400240045a5000002d282d280acc0acc04940494006a006a0045a5000002d282d28075c075c03120312003f003f0045a5000002d282d2803bc03bc018a018a001c001c0045a5000002d282d280dd80dd805460546007a007a0035a5000002d282d280acc0acc04040404005200520045a5000002d282d28075c075c02aa02aa002f002f0045a5000002d282d2803bc03bc01520152001400140045a5000002d282d2810801080058a058a007f007f0045a5000002d282d280dd80dd804800480005b005b0045a5000002d282d280acc0acc03620362003a003a0035a5000002d282d28075c075c02360236001f001f0045a5000002d282d2803bc03bc01140114000c000c0045a5000002d282d2812b012b005460546007900790045a5000002d282d2810801080047c047c005900590045a5000002d282d280dd80dd803980398003c003c0045a5000002d282d280acc0acc02a802a8002300230035a5000002d282d28075c075c01b401b4001000100045a5000002d282d2803bc03bc00cc00cc000400040045a5000002d282d281468146804880488006600660045a5000002d282d2812b012b003fa03fa004e004e0045a5000002d282d281080108003540354003600360035a5000002d282d280dd80dd8029e029e002100210045a5000002d282d280acc0acc01e401e4000f000f0045a5000002d282d28075c075c01300130000400040045a5000002d282d2815b015b0035c035c004c004c0045a5000002d282d281468146803060306003c003c0035a5000002d282d2812b012b002a002a0002c002c0045a5000002d282d281080108002280228001c001c0045a5000002d282d280dd80dd801a801a8000e000e0045a5000002d282d280acc0acc012a012a000400040045a5000002d282d2815b015b001ae01ae002200220045a5000002d282d281468146801800180001a001a0045a5000002d282d2812b012b001480148001200120045a5000002d282d281080108001080108000a000a0045a5000002d282d280dd80dd800c400c4000300030045a5000002d282d2803bc03bc002800280000000000c5a5000002d282d28075c075c000000000000000001b5a5000002d282d280acc0acc05080508003b003b0045a5000002d282d28075c075c03660366002300230045a5000002d282d2803bc03bc01b601b6001000100045a5000002d282d280dd80dd805f405f4004600460045a5000002d282d280acc0acc04940494002f002f0035a5000002d282d28075c075c03120312001b001b0045a5000002d282d2803bc03bc018a018a000c000c0045a5000002d282d281080108006700670004b004b0045a5000002d282d280dd80dd805460546003600360045a5000002d282d280acc0acc04040404002300230035a5000002d282d28075c075c02aa02aa001300130045a5000002d282d2803bc03bc01520152000800080045a5000002d282d2812b012b006740674004b004b0045a5000002d282d2810801080058a058a003700370045a5000002d282d280dd80dd804800480002600260045a5000002d282d280acc0acc03620362001700170035a5000002d282d28075c075c02360236000b000b0045a5000002d282d2803bc03bc01140114000400040045a5000002d282d281468146805f205f2004400440045a5000002d282d2812b012b005460546003400340045a5000002d282d2810801080047c047c002400240045a5000002d282d280dd80dd803980398001700170035a5000002d282d280acc0acc02a802a8000c000c0045a5000002d282d28075c075c01b401b4000400040045a5000002d282d2815b015b004fc04fc003900390045a5000002d282d281468146804880488002d002d0045a5000002d282d2812b012b003fa03fa002100210035a5000002d282d281080108003540354001500150045a5000002d282d280dd80dd8029e029e000c000c0045a5000002d282d280acc0acc01e401e4000400040045a5000002d282d2815b015b0035c035c002200220035a5000002d282d281468146803060306001a001a0045a5000002d282d2812b012b002a002a0001200120045a5000002d282d281080108002280228000a000a0045a5000002d282d280dd80dd801a801a8000400040045a5000002d282d2803bc03bc005800580000000000c5a5000002d282d2815b015b001ae01ae000f000f0045a5000002d282d281468146801800180000b000b0045a5000002d282d2812b012b001480148000700070045a5000002d282d281080108001080108000300030045a5000002d282d28075c075c005200520000000000b5a5000002d282d280acc0acc000000000000000001e5a5000002d282d280dd80dd8067e067e000000000045a5000002d282d280acc0acc05080508000000000045a5000002d282d28075c075c03660366000000000045a5000002d282d2803bc03bc01b601b6000000000045a5000002d282d281080108007320732000000000045a5000002d282d280dd80dd805f405f4000000000035a5000002d282d280acc0acc04940494000000000045a5000002d282d28075c075c03120312000000000045a5000002d282d2803bc03bc018a018a000000000045a5000002d282d2812b012b007700770000000000045a5000002d282d281080108006700670000000000045a5000002d282d280dd80dd805460546000000000035a5000002d282d280acc0acc04040404000000000045a5000002d282d28075c075c02aa02aa000000000045a5000002d282d2803bc03bc01520152000000000045a5000002d282d281468146807380738000000000045a5000002d282d2812b012b006740674000000000045a5000002d282d2810801080058a058a000000000035a5000002d282d280dd80dd804800480000000000045a5000002d282d280acc0acc03620362000000000045a5000002d282d28075c075c02360236000000000045a5000002d282d2803bc03bc01140114000000000045a5000002d282d2815b015b0067e067e000000000035a5000002d282d281468146805f205f2000000000045a5000002d282d2812b012b005460546000000000045a5000002d282d2810801080047c047c000000000045a5000002d282d280dd80dd803980398000000000045a5000002d282d280acc0acc02a802a8000000000045a5000002d282d28075c075c01b401b4000000000045a5000002d282d2803bc03bc00cc00cc000000000075a5000002d282d280000000000000000000000000ef5a5000002d282d2815b015b004fc04fc000000000045a5000002d282d281468146804880488000000000045a5000002d282d2812b012b003fa03fa000000000045a5000002d282d281080108003540354000000000045a5000002d282d280dd80dd8029e029e000000000045a5000002d282d280acc0acc01e401e4000000000035a5000002d282d28075c075c01300130000000000085a5000002d282d2803bc03bc008e008e0000000000c5a5000002d282d2815b015b0035c035c000000000045a5000002d282d281468146803060306000000000045a5000002d282d2812b012b002a002a0000000000045a5000002d282d281080108002280228000000000045a5000002d282d280dd80dd801a801a8000000000035a5000002d282d280acc0acc012a012a000000000085a5000002d282d28075c075c00ba00ba0000000000b5a5000002d282d2815b015b001ae01ae000000000045a5000002d282d281468146801800180000000000045a5000002d282d2812b012b001480148000000000045a5000002d282d281080108001080108000000000045a5000002d282d280dd80dd800c400c4000000000075a5000002d282d280acc0acc008800880000000000b5a5000002d282d2815b015b000000000000000000135a5000002d282d281468146800000000000000000175a5000002d282d2812b012b0000000000000000001c5a5000002d282d281080108000000000000000000205a5000002d282d280dd80dd80000000000000000022
def indices2_7 : ℕ := 0x1a01a01a01a0fa0fa0fa0fa01a01a01a01a0f90f90f90f90f80f80f80f801a01a01a01a0f70f70f70f60f60f60f60f50f50f50f501a01a01a01a00000000000003903903903906306306306308a08a08a01a01a01a01a01a01a01a01a0f40f40f40f401a01a01a01a0f30f30f30f30f20f20f20f201a01a01a0f10f10f10f10f00f00f00f00ef0ef0ef0ef01a01a01a01a0ee0ee0ee0ee0ed0ed0ed0ed0ec0ec0ec0eb0eb0eb0eb01a01a01a01a00100100100100000000000003903903903906306306306308a08a08a01a01a01a01a01a01a01a01a0ea0ea0ea0ea01a01a01a01a0e90e90e90e90e80e80e801a01a01a01a0e70e70e70e70e60e60e60e60e50e50e50e501a01a01a01a0e40e40e40e40e30e30e30e20e20e20e20e10e10e10e101a01a01a01a0e00e00e00e00df0df0df0df0de0de0de0de0dd0dd0dd0dc0dc0dc0dc01a01a01a01a00200200200200100100100100000000000003903903903906306306308a08a08a08a01a01a01a01a01a01a01a01a0db0db0db0db01a01a01a01a0da0da0da0da0d90d90d901a01a01a01a0d80d80d80d80d70d70d70d70d60d60d60d601a01a01a01a0d50d50d50d40d40d40d40d30d30d30d30d20d20d20d201a01a01a01a0d10d10d10d10d00d00d00d00cf0cf0cf0ce0ce0ce0ce0cd0cd0cd0cd01a01a01a01a0cc0cc0cc0cc0cb0cb0cb0cb0ca0ca0ca0ca0c90c90c90c80c80c80c80c70c70c70c701a01a01a01a00300300300300200200200200100100100100000000003903903903906306306306308a08a08a08a01a01a01a01a01a01a01a01a0c60c60c60c601a01a01a0c50c50c50c50c40c40c40c401a01a01a01a0c30c30c30c30c20c20c20c20c10c10c10c101a01a01a0c00c00c00c00bf0bf0bf0bf0be0be0be0be0bd0bd0bd0bd01a01a01a01a0bc0bc0bc0bb0bb0bb0bb0ba0ba0ba0ba0b90b90b90b90b80b80b80b801a01a01a01a0b70b70b70b70b60b60b60b50b50b50b50b40b40b40b40b30b30b30b30b20b20b20b201a01a01a01a0b10b10b10b10b00b00b00af0af0af0af0ae0ae0ae0ae0ad0ad0ad0ad0ac0ac0ac0ac06406406406401a01a01a01a00400400400300300300300200200200200100100100100000000000003903903903906306306306308a08a08a01a01a01a01a0ab0ab0ab0ab01a01a01a01a0aa0aa0aa0aa0a90a90a90a901a01a01a0a80a80a80a80a70a70a70a70a60a60a60a601a01a01a01a0a50a50a50a50a40a40a40a40a30a30a30a20a20a20a201a01a01a01a0a10a10a10a10a00a00a00a009f09f09f09f09e09e09e09e09d09d09d01a01a01a01a09c09c09c09c09b09b09b09b09a09a09a09a09909909909909809809809809709709701a01a01a01a09609609609609509509509509409409409409309309309309209209209209109109103f03f03f03f01a01a01a01a09009009009008f08f08f08f08e08e08e08e08d08d08d08d08c08c08c08b08b08b08b03a03a03a03a06406406406401a01a01a01a00400400400400300300300200200200200100100100100000000000003903903903906306306306308a08a08a08a08908908908808808808801a01a01a01a08708708708708608608608608508508508501a01a01a01a08408408408308308308308208208208208108108108101a01a01a01a08008008008007f07f07f07f07e07e07e07d07d07d07d07c07c07c07c01a01a01a01a07b07b07b07b07a07a07a07a07907907907907807807807707707707707607607607601a01a01a01a07507507507507407407407407307307307207207207207107107107107007007007001201201201201a01a01a01a06f06f06f06f06e06e06e06d06d06d06d06c06c06c06c06b06b06b06b06a06a06a06a00b00b00b00b03f03f03f03f01a01a01a06906906906906806806806806706706706706606606606606506506506500500500500503a03a03a06406406406400400400400400300300300300200200200200100100100100000000000003903903906306306306306206206206206106106106106006006006001a01a01a01a05f05f05f05f05e05e05e05d05d05d05d05c05c05c05c01a01a01a01a05b05b05b05b05a05a05a05a05905905905805805805805705705705701a01a01a01a05605605605605505505505505405405405405305305305205205205205105105105101a01a01a01a05005005005004f04f04f04f04e04e04e04e04d04d04d04c04c04c04c04b04b04b04b01b01b01b01b01a01a01a01a04a04a04a04a04904904904904804804804704704704704604604604604504504504501301301301301201201201201a01a01a01a04404404404304304304304204204204204104104104104004004004000c00c00c00c00b00b00b03f03f03f03f03e03e03e03e03d03d03d03d03c03c03c03c03b03b03b03b00600600600600500500503a03a03a03a00400400400400300300300300200200200200100100100100000000000003903903903803803803803703703703703603603603603503503503501a01a01a01a03403403403403303303303203203203203103103103103003003003001a01a01a01a02f02f02f02f02e02e02e02e02d02d02d02c02c02c02c02b02b02b02b02a02a02a02a01a01a01a01a02902902902902802802802802702702702602602602602502502502502402402402402302302302301a01a01a01a02202202202102102102102002002002001f01f01f01f01e01e01e01e01d01d01d01d01c01c01c01c01b01b01b01a01a01a01a01901901901901801801801801701701701701601601601601501501501501401401401301301301301201201201201101101101101001001001000f00f00f00f00e00e00e00e00d00d00d00c00c00c00c00b00b00b00b00a00a00a00a009009009009008008008008007007007007006006006005005005005004004004004003003003003002002002002001001001001000000000
theorem valid2_7 : checkProfile 2 {0,1,2} 251 data2_7 indices2_7 = true := by
  decide +kernel

def data2_8 : ℕ := 0x5a5000000000000000002d28000043bc00004f060ed5a5000000768000003b42d2801da43bc00ed4f060e65a5000000e980000074c2d2803a643bc01d34f060d85a500000155800000aac2d28055643bc02ab4f060c85a5000001b9800000dcc2d2806e643bc03734f060b05a50000021180000108c2d28084643bc04234f0608e5a5000002588000012c42d28096243bc04b14f0606e5a50000028f80000147c2d280a3e43bc051f4f0604d5a5000002b60000015b02d280ad843bc056c4f06039
def indices2_8 : ℕ := 0x8008008008008008008008007007007007008008008008007007007007006006006006008008008007007007007006006006006005005005005008008008008007007007007006006006006005005005004004004004008008008008008008008008007007007007008008008008007007007007006006006008008008008007007007007006006006006005005005005008008008008007007007007006006006005005005005004004004004008008008008007007007007006006006006005005005005004004004003003003003008008008008008008008008007007007007008008008008007007007006006006006008008008008007007007007006006006006005005005005008008008008007007007006006006006005005005005004004004004008008008008007007007007006006006006005005005004004004004003003003003008008008008007007007007006006006006005005005005004004004003003003003002002002002008008008008008008008008007007007007008008008008007007007006006006006008008008008007007007007006006006006005005005005008008008007007007007006006006006005005005005004004004004008008008008007007007007006006006005005005005004004004004003003003003008008008008007007007007006006006006005005005004004004004003003003003002002002002008008008008007007007007006006006006005005005004004004004003003003003002002002002001001001001008008008008008008008008007007007008008008008007007007007006006006006008008008008007007007007006006006006005005005008008008008007007007007006006006006005005005005004004004004008008008007007007007006006006006005005005005004004004004003003003003008008008008007007007006006006006005005005005004004004004003003003003002002002002008008008008007007007006006006006005005005005004004004004003003003003002002002002001001001001008008008007007007007006006006006005005005005004004004004003003003003002002002002001001001000000000000008008008008007007007007008008008008007007007007006006006008008008008007007007007006006006006005005005005008008008008007007007007006006006005005005005004004004004008008008008007007007007006006006006005005005005004004004003003003003008008008008007007007007006006006006005005005005004004004004003003003002002002002008008008008007007007007006006006006005005005005004004004004003003003002002002002001001001001008008008008007007007007006006006006005005005005004004004003003003003002002002002001001001001000000000000007007007007006006006005005005005004004004004003003003003002002002002001001001001000000000000008008008007007007007006006006006008008008008007007007007006006006006005005005005008008008007007007007006006006006005005005005004004004004008008008008007007007007006006006005005005005004004004004003003003003008008008008007007007007006006006006005005005004004004004003003003003002002002002008008008008007007007007006006006005005005005004004004004003003003003002002002002001001001001008008008008007007007006006006006005005005005004004004004003003003003002002002002001001001001000000000007007007007006006006006005005005005004004004004003003003003002002002002001001001000000000000006006006006005005005005004004004004003003003003002002002002001001001000000000000008008008008007007007007006006006006005005005005008008008008007007007006006006006005005005005004004004004008008008008007007007007006006006005005005005004004004004003003003003008008008008007007007007006006006006005005005004004004004003003003003002002002002008008008008007007007007006006006006005005005004004004004003003003003002002002002001001001001008008008008007007007007006006006005005005005004004004004003003003003002002002002001001001001000000000000007007007006006006006005005005005004004004004003003003003002002002002001001001000000000000006006006006005005005005004004004004003003003003002002002002001001001000000000000005005005005004004004004003003003003002002002002001001001001000000000008008008008007007007007006006006006005005005005004004004004008008008008007007007006006006006005005005005004004004004003003003003008008008008007007007007006006006005005005005004004004004003003003003002002002002008008008008007007007007006006006005005005005004004004004003003003003002002002002001001001001008008008007007007007006006006006005005005005004004004004003003003003002002002002001001001000000000000007007007007006006006006005005005005004004004004003003003003002002002001001001001000000000000006006006006005005005005004004004004003003003003002002002001001001001000000000000005005005005004004004004003003003003002002002002001001001000000000000004004004004003003003003002002002002001001001001000000000
theorem valid2_8 : checkProfile 2 {3} 9 data2_8 indices2_8 = true := by
  decide +kernel

def data2_9 : ℕ := 0x5a5000000000000000002d28000043bc000020820135a5000000768000003b42d2801da43bc00da20820105a5000000e980000074c2d2803a643bc01b0208200c5a500000155800000aac2d28055643bc027c20820075a5000001b9800000dcc2d2806e643bc033d20820045a5000000000000000002d28000043bc00001e9c0185a5000000768000003b42d2801da43bc00c21e9c0145a5000000e980000074c2d2803a643bc01841e9c00e5a500000155800000aac2d28055643bc02421e9c00c5a5000001b9800000dcc2d2806e643bc02f71e9c0075a50000021180000108c2d28084643bc039c1e9c0045a5000000000000000002d28000043bc00001c1401c5a5000000768000003b42d2801da43bc00a61c140165a5000000e980000074c2d2803a643bc01521c140145a500000155800000aac2d28055643bc01fc1c1400f5a5000001b9800000dcc2d2806e643bc02a21c1400b5a50000021180000108c2d28084643bc033c1c140085a5000002588000012c42d28096243bc03be1c140045a5000000000000000002d28000043bc000018d201f5a5000000768000003b42d2801da43bc008718d201b5a5000000e980000074c2d2803a643bc011818d20175a500000155800000aac2d28055643bc01ab18d20125a5000001b9800000dcc2d2806e643bc023f18d20105a50000021180000108c2d28084643bc02c918d200c5a5000002588000012c42d28096243bc033f18d20085a50000028f80000147c2d280a3e43bc03a118d20045a5000000000000000002d28000043bc000014c40225a5000000768000003b42d2801da43bc006514c401d5a5000000e980000074c2d2803a643bc00d914c401c5a500000155800000aac2d28055643bc015014c40175a5000001b9800000dcc2d2806e643bc01cd14c40145a50000021180000108c2d28084643bc024314c40105a5000002588000012c42d28096243bc02a914c400c5a50000028f80000147c2d280a3e43bc02ff14c40075a5000002b60000015b02d280ad843bc034114c40045a5000000000000000002d28000043bc0000100e0205a5000000768000003b42d2801da43bc0045100e0245a5000000e980000074c2d2803a643bc0095100e01d5a500000155800000aac2d28055643bc00ef100e01c5a5000001b9800000dcc2d2806e643bc0150100e0165a50000021180000108c2d28084643bc01b0100e0125a5000002588000012c42d28096243bc0204100e0105a50000028f80000147c2d280a3e43bc024a100e00c5a5000002b60000015b02d280ad843bc0280100e0085a5000000000000000002d28000043bc00000aec01a5a5000000768000003b42d2801da43bc002b0aec01f5a5000000e980000074c2d2803a643bc005c0aec0225a500000155800000aac2d28055643bc00940aec01f5a5000001b9800000dcc2d2806e643bc00d60aec01c5a50000021180000108c2d28084643bc011a0aec0185a5000002588000012c42d28096243bc01560aec0145a50000028f80000147c2d280a3e43bc01880aec00e5a5000002b60000015b02d280ad843bc01b00aec00b5a5000000000000000002d28000043bc000005820185a5000000768000003b42d2801da43bc0013058201a5a5000000e980000074c2d2803a643bc002a058201e5a500000155800000aac2d28055643bc004405820225a5000001b9800000dcc2d2806e643bc006405820205a50000021180000108c2d28084643bc0088058201c5a5000002588000012c42d28096243bc00a805820185a50000028f80000147c2d280a3e43bc00c205820125a5000002b60000015b02d280ad843bc00d8058200f5a5000000000000000002d28000043bc000000000135a5000000768000003b42d2801da43bc000000000175a5000000e980000074c2d2803a643bc0000000001a5a500000155800000aac2d28055643bc000000000205a5000001b9800000dcc2d2806e643bc000000000245a50000021180000108c2d28084643bc000000000205a5000002588000012c42d28096243bc0000000001a5a50000028f80000147c2d280a3e43bc000000000165a5000002b60000015b02d280ad843bc00000000013
def indices2_9 : ℕ := 0x4604604604604604604604604504504504504604604604604504504504504404404404404604604604504504504504404404404404304304304304604604604604504504504504404404404404304304304204204204204104104104104104104104104004004004004104104104104004004004003f03f03f04104104104104004004004003f03f03f03f03e03e03e03e04104104104104004004004003f03f03f03e03e03e03e03d03d03d03d04104104104104004004004003f03f03f03f03e03e03e03e03d03d03d03c03c03c03c03b03b03b03b03b03b03b03b03a03a03a03a03b03b03b03b03a03a03a03903903903903b03b03b03b03a03a03a03a03903903903903803803803803b03b03b03b03a03a03a03903903903903803803803803703703703703b03b03b03b03a03a03a03a03903903903903803803803703703703703603603603603b03b03b03b03a03a03a03a03903903903903803803803803703703703603603603603503503503503403403403403403403403403303303303303403403403403303303303203203203203403403403403303303303303203203203203103103103103403403403303303303303203203203203103103103103003003003003403403403403303303303303203203203103103103103003003003002f02f02f02f03403403403403303303303303203203203203103103103003003003002f02f02f02f02e02e02e02e03403403403403303303303303203203203203103103103003003003002f02f02f02f02e02e02e02e02d02d02d02d02c02c02c02c02c02c02c02c02b02b02b02c02c02c02c02b02b02b02b02a02a02a02a02c02c02c02c02b02b02b02b02a02a02a02a02902902902c02c02c02c02b02b02b02b02a02a02a02a02902902902902802802802802c02c02c02b02b02b02b02a02a02a02a02902902902902802802802802702702702702c02c02c02c02b02b02b02a02a02a02a02902902902902802802802802702702702702602602602602c02c02c02c02b02b02b02a02a02a02a02902902902902802802802802702702702702602602602602502502502502c02c02c02b02b02b02b02a02a02a02a02902902902902802802802802702702702702602602602602502502502402402402402302302302302202202202202302302302302202202202202102102102302302302302202202202202102102102102002002002002302302302302202202202202102102102002002002001f01f01f01f02302302302302202202202202102102102102002002002001f01f01f01e01e01e01e02302302302302202202202202102102102102002002002001f01f01f01f01e01e01e01d01d01d01d02302302302302202202202202102102102102002002002001f01f01f01f01e01e01e01d01d01d01d01c01c01c01c02302302302302202202202202102102102102002002002001f01f01f01e01e01e01e01d01d01d01d01c01c01c01c01b01b01b01b02202202202202102102102002002002001f01f01f01f01e01e01e01e01d01d01d01d01c01c01c01c01b01b01b01b01a01a01a01901901901901801801801801a01a01a01a01901901901901801801801801701701701701a01a01a01901901901901801801801801701701701701601601601601a01a01a01a01901901901901801801801701701701701601601601601501501501501a01a01a01a01901901901901801801801801701701701601601601601501501501501401401401401a01a01a01a01901901901901801801801701701701701601601601601501501501501401401401401301301301301a01a01a01a01901901901801801801801701701701701601601601601501501501501401401401401301301301301201201201901901901901801801801801701701701701601601601601501501501501401401401401301301301201201201201801801801801701701701701601601601601501501501501401401401401301301301201201201201101101101101001001001000f00f00f00f00e00e00e00e01101101101101001001000f00f00f00f00e00e00e00e00d00d00d00d01101101101101001001001000f00f00f00e00e00e00e00d00d00d00d00c00c00c00c01101101101101001001001000f00f00f00f00e00e00e00d00d00d00d00c00c00c00c00b00b00b00b01101101101101001001001000f00f00f00f00e00e00e00d00d00d00d00c00c00c00c00b00b00b00b00a00a00a00a01101101101101001001001000f00f00f00e00e00e00e00d00d00d00d00c00c00c00c00b00b00b00b00a00a00a00a00900900900901001001000f00f00f00f00e00e00e00e00d00d00d00d00c00c00c00c00b00b00b00b00a00a00a00900900900900f00f00f00f00e00e00e00e00d00d00d00d00c00c00c00c00b00b00b00b00a00a00a00900900900900e00e00e00e00d00d00d00d00c00c00c00c00b00b00b00b00a00a00a00a009009009008008008008007007007007006006006006005005005005004004004004008008008008007007007006006006006005005005005004004004004003003003003008008008008007007007007006006006005005005005004004004004003003003003002002002002008008008008007007007007006006006005005005005004004004004003003003003002002002002001001001001008008008007007007007006006006006005005005005004004004004003003003003002002002002001001001000000000000007007007007006006006006005005005005004004004004003003003003002002002001001001001000000000000006006006006005005005005004004004004003003003003002002002001001001001000000000000005005005005004004004004003003003003002002002002001001001000000000000004004004004003003003003002002002002001001001001000000000
theorem valid2_9 : checkProfile 2 {0,3} 71 data2_9 indices2_9 = true := by
  decide +kernel

def data2_10 : ℕ := 0x5a5000000000000000002d280000000000002d280135a5000000000000000002d28000003a800002efc0175a5000000768000003b42d280000000000002d280185a5000000000000000002d2800000744000030ca01c5a5000000768000003b42d28002603a800132efc01b5a5000000e980000074c2d280000000000002d2801b5a5000000000000000002d2800000ab00000328001e5a5000000768000003b42d2800540744002a30ca01c5a5000000e980000074c2d28005603a8002b2efc01f5a500000155800000aac2d280000000000002d2801e5a5000000000000000002d28000015a8000037fc0135a5000000768000003b42d2801b415a800da37fc0105a5000000e980000074c2d28036015a801b037fc00c5a500000155800000aac2d2804f815a8027c37fc0085a5000001b9800000dcc2d28067815a8033c37fc0045a5000000000000000002d28000014680000375c0185a5000000768000003b42d280184146800c2375c0115a5000000e980000074c2d28030e14680187375c00f5a500000155800000aac2d28048814680244375c00c5a5000001b9800000dcc2d2805f0146802f8375c0085a50000021180000108c2d2807381468039c375c0045a5000000000000000002d28000012b40000368201b5a5000000768000003b42d28014e12b400a736820185a5000000e980000074c2d2802a812b4015436820125a500000155800000aac2d2803fe12b401ff36820105a5000001b9800000dcc2d28054612b402a3368200c5a50000021180000108c2d28067612b4033b36820085a5000002588000012c42d28077a12b403bd36820045a5000000000000000002d280000108c0000356e0205a5000000768000003b42d28010e108c0087356e01b5a5000000e980000074c2d280232108c0119356e0155a500000155800000aac2d28035e108c01af356e0125a5000001b9800000dcc2d280482108c0241356e0105a50000021180000108c2d280592108c02c9356e00c5a5000002588000012c42d28067e108c033f356e0085a50000028f80000147c2d280742108c03a1356e0045a5000000000000000002d2800000dd4000034120235a5000000768000003b42d2800c80dd40064341201f5a5000000e980000074c2d2801ae0dd400d7341201c5a500000155800000aac2d2802a20dd4015134120165a5000001b9800000dcc2d28039a0dd401cd34120135a50000021180000108c2d2804840dd4024234120105a5000002588000012c42d2805500dd402a8341200c5a50000028f80000147c2d2805fc0dd402fe34120075a5000002b60000015b02d2806800dd4034034120045a5000000768000003b42d28008c0ab0004632800245a5000000e980000074c2d28012a0ab00095328001d5a500000155800000aac2d2801e40ab000f2328001c5a5000001b9800000dcc2d2802a40ab0015232800185a50000021180000108c2d28035e0ab001af32800135a5000002588000012c42d2804040ab00202328000f5a50000028f80000147c2d2804920ab00249328000c5a5000002b60000015b02d2804fe0ab0027f32800085a5000000e980000074c2d2800ba0744005d30ca0235a500000155800000aac2d28012e0744009730ca0205a5000001b9800000dcc2d2801ae074400d730ca01c5a50000021180000108c2d2802300744011830ca0175a5000002588000012c42d2802a80744015430ca0135a50000028f80000147c2d2803100744018830ca00f5a5000002b60000015b02d28035e074401af30ca00b5a500000155800000aac2d28008c03a800462efc0225a5000001b9800000dcc2d2800c803a800642efc01f5a50000021180000108c2d28010c03a800862efc01c5a5000002588000012c42d28014c03a800a62efc0185a50000028f80000147c2d28018403a800c22efc0115a5000002b60000015b02d2801b003a800d82efc0105a5000001b9800000dcc2d280000000000002d280225a50000021180000108c2d280000000000002d280205a5000002588000012c42d280000000000002d2801c5a50000028f80000147c2d280000000000002d280165a5000002b60000015b02d280000000000002d28012
def indices2_10 : ℕ := 0x2202202202204004004004001901901901904304304304303f03f03f03f01101101101104504504504204204204203e03e03e03e00a00a00a00a04604604604604404404404404104104104103d03d03d00400400400402a02a02a02a02202202202202102102102104004004004001901901901901801801804304304304303f03f03f03f01101101101101001001001004504504504504204204204203e03e03e00a00a00a00a00900900900904604604604604404404404404104104104103d03d03d03d00400400400300300300303103103103102a02a02a02a02902902902902202202202202102102102002002002004004004004001901901901901801801801801701701701704304304304303f03f03f01101101101101001001001000f00f00f00f04504504504504204204204203e03e03e03e00a00a00a00900900900900800800800804604604604604404404404404104104104103d03d03d03d00400400400300300300300200200200203703703703703103103103103003003003002a02a02a02a02902902902802802802802202202202202102102102102002002002001f01f01f01f04004004001901901901901801801801801701701701701601601601604304304304303f03f03f03f01101101101001001001000f00f00f00f00e00e00e00e04504504504504204204204203e03e03e03e00a00a00a00900900900900800800800800700700700704604604604604404404404404104104104103d03d03d00400400400400300300300300200200200200100100100103c03c03c03c03703703703703603603603103103103103003003003002f02f02f02f02a02a02a02a02902902902902802802802802702702702202202202202102102102102002002002001f01f01f01f01e01e01e01e04004004001901901901901801801801801701701701701601601601601501501501504304304304303f03f03f01101101101101001001001000f00f00f00f00e00e00e00e00d00d00d00d04504504504504204204203e03e03e03e00a00a00a00a00900900900900800800800800700700700700600600600604604604604404404404404104104104103d03d03d03d00400400400400300300300300200200200200100100100000000000003c03c03c03c03b03b03b03b03703703703703603603603603503503503103103103103003003003002f02f02f02f02e02e02e02e02a02a02a02a02902902902902802802802702702702702602602602602202202202202102102102102002002002001f01f01f01f01e01e01e01d01d01d01d04004004004001901901901901801801801801701701701701601601601601501501501401401401404304304304303f03f03f03f01101101101101001001001000f00f00f00f00e00e00e00d00d00d00d00c00c00c00c04504504504504204204204203e03e03e03e00a00a00a00a00900900900800800800800700700700700600600600600500500500504404404404404104104103d03d03d03d00400400400400300300300300200200200200100100100100000000000003c03c03c03b03b03b03b03a03a03a03a03703703703703603603603603503503503503403403403403103103103003003003002f02f02f02f02e02e02e02e02d02d02d02d02a02a02a02a02902902902902802802802702702702702602602602602502502502502202202202202102102102102002002002001f01f01f01e01e01e01e01d01d01d01d01c01c01c01c04004004004001901901901901801801801701701701701601601601601501501501501401401401401301301301304304304304303f03f03f01101101101101001001001000f00f00f00f00e00e00e00e00d00d00d00d00c00c00c00c00b00b00b04204204204203e03e03e03e00a00a00a00a00900900900900800800800800700700700700600600600500500500504104104104103d03d03d03d00400400400400300300300300200200200200100100100000000000003c03c03c03c03b03b03b03b03a03a03a03a03903903903903703703703703603603603503503503503403403403403303303303303103103103103003003003002f02f02f02e02e02e02e02d02d02d02d02c02c02c02c02a02a02a02a02902902902902802802802802702702702602602602602502502502502402402402402202202202202102102102102002002002001f01f01f01e01e01e01e01d01d01d01d01c01c01c01c01b01b01b01b04004004004001901901901901801801801701701701701601601601601501501501501401401401401301301301301201201201203f03f03f01101101101101001001001000f00f00f00f00e00e00e00e00d00d00d00d00c00c00c00b00b00b00b03e03e03e03e00a00a00a00a00900900900900800800800800700700700700600600600500500500503d03d03d03d00400400400400300300300300200200200200100100100100000000003c03c03c03c03b03b03b03b03a03a03a03a03903903903903803803803803703703703703603603603503503503503403403403403303303303303203203203203103103103103003003003002f02f02f02e02e02e02e02d02d02d02d02c02c02c02c02b02b02b02b02a02a02a02a02902902902902802802802702702702702602602602602502502502502402402402402302302302302202202202102102102102002002002001f01f01f01f01e01e01e01e01d01d01d01d01c01c01c01c01b01b01b01a01a01a01a01901901901901801801801801701701701701601601601601501501501501401401401301301301301201201201201101101101101001001001000f00f00f00f00e00e00e00e00d00d00d00c00c00c00c00b00b00b00b00a00a00a00a009009009009008008008008007007007007006006006005005005005004004004004003003003003002002002002001001001001000000000
theorem valid2_10 : checkProfile 2 {1,3} 71 data2_10 indices2_10 = true := by
  decide +kernel

def data2_11 : ℕ := 0x5a5000000000000000002d2800000dd40000067e0045a5000000000000000002d2800000ab0000004fc0045a5000000768000003b42d28008c0ab0003b04fc0045a5000000000000000002d28000007440000035e0045a5000000768000003b42d28005407440023035e0045a5000000e980000074c2d2800ba0744004e035e0045a5000000000000000002d28000003a8000001ae0035a5000000768000003b42d28002603a8000f01ae0045a5000000e980000074c2d28005603a8002301ae0045a500000155800000aac2d28008c03a8003a01ae0045a5000000000000000002d280000108c000007380045a5000000000000000002d2800000dd4000005f40045a5000000768000003b42d2800c80dd4004505f40045a5000000000000000002d2800000ab0000004880045a5000000768000003b42d28008c0ab0002f04880045a5000000e980000074c2d28012a0ab0006604880035a5000000000000000002d28000007440000030a0045a5000000768000003b42d2800540744001b030a0045a5000000e980000074c2d2800ba0744003e030a0045a500000155800000aac2d28012e07440069030a0045a5000000000000000002d28000003a8000001800045a5000000768000003b42d28002603a8000b01800045a5000000e980000074c2d28005603a8001b01800035a500000155800000aac2d28008c03a8002e01800045a5000001b9800000dcc2d2800c803a8004501800045a5000000000000000002d28000012b4000007740045a5000000000000000002d280000108c000006780045a5000000768000003b42d28010e108c004c06780045a5000000000000000002d2800000dd40000054a0045a5000000768000003b42d2800c80dd40035054a0035a5000000e980000074c2d2801ae0dd40079054a0045a5000000000000000002d2800000ab0000003fe0045a5000000768000003b42d28008c0ab0002303fe0045a5000000e980000074c2d28012a0ab0004f03fe0045a500000155800000aac2d2801e40ab0008903fe0045a5000000000000000002d2800000744000002a60045a5000000768000003b42d2800540744001302a60035a5000000e980000074c2d2800ba0744002e02a60045a500000155800000aac2d28012e0744005102a60045a5000001b9800000dcc2d2801ae0744007b02a60045a5000000000000000002d28000003a80000014a0045a5000000768000003b42d28002603a80007014a0045a5000000e980000074c2d28005603a80013014a0045a500000155800000aac2d28008c03a80022014a0035a5000001b9800000dcc2d2800c803a80035014a0045a50000021180000108c2d28010c03a8004d014a0045a5000000000000000002d2800001468000007380045a5000000000000000002d28000012b4000006760045a5000000768000003b42d28014e12b4004d06760045a5000000000000000002d280000108c000005900045a5000000768000003b42d28010e108c003905900035a5000000e980000074c2d280232108c008105900045a5000000000000000002d2800000dd4000004820045a5000000768000003b42d2800c80dd4002604820045a5000000e980000074c2d2801ae0dd4005a04820045a500000155800000aac2d2802a20dd4009b04820045a5000000000000000002d2800000ab00000035c0035a5000000768000003b42d28008c0ab00017035c0045a5000000e980000074c2d28012a0ab00037035c0045a500000155800000aac2d2801e40ab00066035c0045a5000001b9800000dcc2d2802a40ab0009e035c0045a5000000000000000002d2800000744000002320045a5000000768000003b42d2800540744000b02320045a5000000e980000074c2d2800ba0744001e02320035a500000155800000aac2d28012e0744003902320045a5000001b9800000dcc2d2801ae0744005d02320045a50000021180000108c2d2802300744008402320045a5000000000000000002d28000003a80000010c0045a5000000768000003b42d28002603a80003010c0045a5000000e980000074c2d28005603a8000b010c0045a500000155800000aac2d28008c03a80016010c0035a5000001b9800000dcc2d2800c803a80026010c0045a50000021180000108c2d28010c03a8003a010c0045a5000002588000012c42d28014c03a8004e010c0045a5000000000000000002d28000015a80000067e0045a5000000000000000002d2800001468000005f40045a5000000768000003b42d2801841468004605f40035a5000000000000000002d28000012b40000054a0045a5000000768000003b42d28014e12b40037054a0045a5000000e980000074c2d2802a812b4007d054a0045a5000000000000000002d280000108c000004820045a5000000768000003b42d28010e108c002704820045a5000000e980000074c2d280232108c005d04820045a500000155800000aac2d28035e108c009e04820035a5000000000000000002d2800000dd40000039c0045a5000000768000003b42d2800c80dd40018039c0045a5000000e980000074c2d2801ae0dd4003e039c0045a500000155800000aac2d2802a20dd4006f039c0045a5000001b9800000dcc2d28039a0dd400ab039c0045a5000000000000000002d2800000ab0000002a40035a5000000768000003b42d28008c0ab0000c02a40045a5000000e980000074c2d28012a0ab0002202a40045a500000155800000aac2d2801e40ab0004502a40045a5000001b9800000dcc2d2802a40ab0007102a40045a50000021180000108c2d28035e0ab000a002a40045a5000000000000000002d2800000744000001b00045a5000000768000003b42d2800540744000401b00035a5000000e980000074c2d2800ba0744001001b00045a500000155800000aac2d28012e0744002301b00045a5000001b9800000dcc2d2801ae0744003f01b00045a50000021180000108c2d2802300744005e01b00045a5000002588000012c42d2802a80744007e01b00045a5000000000000000002d28000003a8000000c80045a5000000768000003b42d28002603a8000000c80035a5000000e980000074c2d28005603a8000400c80045a500000155800000aac2d28008c03a8000b00c80045a5000001b9800000dcc2d2800c803a8001700c80045a50000021180000108c2d28010c03a8002700c80045a5000002588000012c42d28014c03a8003700c80045a50000028f80000147c2d28018403a8004700c80045a5000000000000000002d2800000000000000000135a5000000000000000002d28000015a8000004fc0045a5000000768000003b42d2801b415a8003a04fc0045a5000000000000000002d2800001468000004880045a5000000768000003b42d2801841468002e04880045a5000000e980000074c2d28030e1468006804880035a5000000000000000002d28000012b4000003fe0045a5000000768000003b42d28014e12b4002303fe0045a5000000e980000074c2d2802a812b4005103fe0045a500000155800000aac2d2803fe12b4008903fe0045a5000000000000000002d280000108c0000035c0045a5000000768000003b42d28010e108c0017035c0045a5000000e980000074c2d280232108c0039035c0035a500000155800000aac2d28035e108c0067035c0045a5000001b9800000dcc2d280482108c009d035c0045a5000000000000000002d2800000dd4000002a40045a5000000768000003b42d2800c80dd4000c02a40045a5000000e980000074c2d2801ae0dd4002202a40045a500000155800000aac2d2802a20dd4004402a40045a5000001b9800000dcc2d28039a0dd4007002a40035a50000021180000108c2d2804840dd400a002a40045a5000000000000000002d2800000ab0000001e20045a5000000768000003b42d28008c0ab0000401e20045a5000000e980000074c2d28012a0ab0000e01e20045a500000155800000aac2d2801e40ab0002601e20045a5000001b9800000dcc2d2802a40ab0004601e20045a50000021180000108c2d28035e0ab0006a01e20035a5000002588000012c42d2804040ab0008e01e20045a5000000000000000002d28000007440000012c0045a5000000768000003b42d28005407440000012c0045a5000000e980000074c2d2800ba07440004012c0045a500000155800000aac2d28012e07440010012c0045a5000001b9800000dcc2d2801ae07440024012c0045a50000021180000108c2d2802300744003c012c0035a5000002588000012c42d2802a807440054012c0045a50000028f80000147c2d2803100744006c012c0045a5000000000000000002d28000003a80000008a0045a5000000768000003b42d28002603a80000008a0045a5000000e980000074c2d28005603a80000008a0045a500000155800000aac2d28008c03a80004008a0045a5000001b9800000dcc2d2800c803a8000c008a0035a50000021180000108c2d28010c03a80018008a0045a5000002588000012c42d28014c03a80024008a0045a50000028f80000147c2d28018403a80030008a0045a5000002b60000015b02d2801b003a8003b008a0045a5000000768000003b42d2800000000000000000185a5000000000000000002d28000015a80000035c0035a5000000768000003b42d2801b415a80023035c0045a5000000e980000074c2d28036015a8004c035c0045a5000000000000000002d2800001468000003080045a5000000768000003b42d2801841468001b03080045a5000000e980000074c2d28030e1468003e03080045a500000155800000aac2d2804881468006603080045a5000000000000000002d28000012b4000002a40035a5000000768000003b42d28014e12b4001302a40045a5000000e980000074c2d2802a812b4002e02a40045a500000155800000aac2d2803fe12b4005002a40045a5000001b9800000dcc2d28054612b4007a02a40045a5000000000000000002d280000108c000002300045a5000000768000003b42d28010e108c000b02300045a5000000e980000074c2d280232108c001e02300035a500000155800000aac2d28035e108c003902300045a5000001b9800000dcc2d280482108c005c02300045a50000021180000108c2d280592108c008402300045a5000000000000000002d2800000dd4000001ae0045a5000000768000003b42d2800c80dd4000401ae0045a5000000e980000074c2d2801ae0dd4000f01ae0045a500000155800000aac2d2802a20dd4002201ae0035a5000001b9800000dcc2d28039a0dd4003e01ae0045a50000021180000108c2d2804840dd4005e01ae0045a5000002588000012c42d2805500dd4007e01ae0045a5000000000000000002d2800000ab00000012a0045a5000000768000003b42d28008c0ab00000012a0045a5000000e980000074c2d28012a0ab00003012a0035a500000155800000aac2d2801e40ab0000f012a0045a5000001b9800000dcc2d2802a40ab00023012a0045a50000021180000108c2d28035e0ab0003b012a0045a5000002588000012c42d2804040ab00053012a0045a50000028f80000147c2d2804920ab0006a012a0045a5000000000000000002d2800000744000000b80045a5000000768000003b42d2800540744000000b80035a5000000e980000074c2d2800ba0744000000b80045a500000155800000aac2d28012e0744000400b80045a5000001b9800000dcc2d2801ae0744001000b80045a50000021180000108c2d2802300744002000b80045a5000002588000012c42d2802a80744003000b80045a50000028f80000147c2d2803100744004000b80045a5000002b60000015b02d28035e0744004e00b80035a5000000768000003b42d28002603a8000000540045a5000000e980000074c2d28005603a8000000540045a500000155800000aac2d28008c03a8000000540045a5000001b9800000dcc2d2800c803a8000400540045a50000021180000108c2d28010c03a8000c00540045a5000002588000012c42d28014c03a8001400540045a50000028f80000147c2d28018403a8001c00540035a5000002b60000015b02d2801b003a8002400540045a5000000e980000074c2d28000000000000000001b5a5000000000000000002d28000015a8000001ae0045a5000000768000003b42d2801b415a8000f01ae0045a5000000e980000074c2d28036015a8002201ae0045a500000155800000aac2d2804f815a8003801ae0045a5000000000000000002d2800001468000001800045a5000000768000003b42d2801841468000b01800035a5000000e980000074c2d28030e1468001b01800045a500000155800000aac2d2804881468002d01800045a5000001b9800000dcc2d2805f01468004501800045a5000000000000000002d28000012b40000014a0045a5000000768000003b42d28014e12b40007014a0045a5000000e980000074c2d2802a812b40013014a0035a500000155800000aac2d2803fe12b40022014a0045a5000001b9800000dcc2d28054612b40036014a0045a50000021180000108c2d28067612b4004e014a0045a5000000000000000002d280000108c0000010c0045a5000000768000003b42d28010e108c0003010c0045a5000000e980000074c2d280232108c000b010c0045a500000155800000aac2d28035e108c0017010c0035a5000001b9800000dcc2d280482108c0027010c0045a50000021180000108c2d280592108c003b010c0045a5000002588000012c42d28067e108c004f010c0045a5000000000000000002d2800000dd4000000c80045a5000000768000003b42d2800c80dd4000000c80045a5000000e980000074c2d2801ae0dd4000400c80045a500000155800000aac2d2802a20dd4000c00c80035a5000001b9800000dcc2d28039a0dd4001800c80045a50000021180000108c2d2804840dd4002800c80045a5000002588000012c42d2805500dd4003800c80045a50000028f80000147c2d2805fc0dd4004600c80045a5000000000000000002d2800000ab00000008a0045a5000000768000003b42d28008c0ab00000008a0045a5000000e980000074c2d28012a0ab00000008a0035a500000155800000aac2d2801e40ab00004008a0045a5000001b9800000dcc2d2802a40ab0000c008a0045a50000021180000108c2d28035e0ab00018008a0045a5000002588000012c42d2804040ab00024008a0045a50000028f80000147c2d2804920ab0002f008a0045a5000002b60000015b02d2804fe0ab0003a008a0045a5000000768000003b42d2800540744000000540035a5000000e980000074c2d2800ba0744000000540045a500000155800000aac2d28012e0744000000540045a5000001b9800000dcc2d2801ae0744000400540045a50000021180000108c2d2802300744000c00540045a5000002588000012c42d2802a80744001400540045a50000028f80000147c2d2803100744001c00540035a5000002b60000015b02d28035e0744002300540045a5000000e980000074c2d28005603a8000000260045a500000155800000aac2d28008c03a8000000260045a5000001b9800000dcc2d2800c803a8000000260045a50000021180000108c2d28010c03a8000400260045a5000002588000012c42d28014c03a8000800260045a50000028f80000147c2d28018403a8000c00260035a5000002b60000015b02d2801b003a8001000260045a500000155800000aac2d28000000000000000001e5a5000000000000000002d28000015a8000000000045a5000000768000003b42d2801b415a8000000000045a5000000e980000074c2d28036015a8000000000045a500000155800000aac2d2804f815a8000000000045a5000001b9800000dcc2d28067815a8000000000045a5000000000000000002d2800001468000000000045a5000000768000003b42d2801841468000000000035a5000000e980000074c2d28030e1468000000000045a500000155800000aac2d2804881468000000000045a5000001b9800000dcc2d2805f01468000000000045a50000021180000108c2d2807381468000000000045a5000000000000000002d28000012b4000000000045a5000000768000003b42d28014e12b4000000000045a5000000e980000074c2d2802a812b4000000000035a500000155800000aac2d2803fe12b4000000000045a5000001b9800000dcc2d28054612b4000000000045a50000021180000108c2d28067612b4000000000045a5000002588000012c42d28077a12b4000000000045a5000000000000000002d280000108c000000000045a5000000768000003b42d28010e108c000000000045a5000000e980000074c2d280232108c000000000035a500000155800000aac2d28035e108c000000000045a5000001b9800000dcc2d280482108c000000000045a50000021180000108c2d280592108c000000000045a5000002588000012c42d28067e108c000000000045a50000028f80000147c2d280742108c000000000045a5000000000000000002d2800000dd4000000000035a5000000768000003b42d2800c80dd4000000000045a5000000e980000074c2d2801ae0dd4000000000045a500000155800000aac2d2802a20dd4000000000045a5000001b9800000dcc2d28039a0dd4000000000045a50000021180000108c2d2804840dd4000000000045a5000002588000012c42d2805500dd4000000000045a50000028f80000147c2d2805fc0dd4000000000035a5000002b60000015b02d2806800dd4000000000045a5000000768000003b42d28008c0ab0000000000045a5000000e980000074c2d28012a0ab0000000000045a500000155800000aac2d2801e40ab0000000000045a5000001b9800000dcc2d2802a40ab0000000000045a50000021180000108c2d28035e0ab0000000000045a5000002588000012c42d2804040ab0000000000035a50000028f80000147c2d2804920ab0000000000045a5000002b60000015b02d2804fe0ab0000000000045a5000000e980000074c2d2800ba0744000000000045a500000155800000aac2d28012e0744000000000045a5000001b9800000dcc2d2801ae0744000000000045a50000021180000108c2d2802300744000000000045a5000002588000012c42d2802a80744000000000035a50000028f80000147c2d2803100744000000000045a5000002b60000015b02d28035e0744000000000045a500000155800000aac2d28008c03a8000000000045a5000001b9800000dcc2d2800c803a8000000000045a50000021180000108c2d28010c03a8000000000045a5000002588000012c42d28014c03a8000000000045a50000028f80000147c2d28018403a8000000000035a5000002b60000015b02d2801b003a8000000000045a5000001b9800000dcc2d2800000000000000000225a50000021180000108c2d2800000000000000000205a5000002588000012c42d28000000000000000001c5a50000028f80000147c2d2800000000000000000165a5000002b60000015b02d280000000000000000012
def indices2_11 : ℕ := 0x14214214214214114114114114014014014013f13f13f13f13e13e13e13e13d13d13d13d13c13c13c13b13b13b13b13a13a13a13a1391391391390d40d40d40d40a70a70a70a707407407407403d03d03d00400400400413813813813813713713713713613613613613513513513513413413413413313313313213213213213113113113113013013013012f12f12f12f12e12e12e12e12d12d12d12d12c12c12c12b12b12b12b12a12a12a12a0d40d40d40d40a70a70a70a707407407407403d03d03d03d00400400400300300300312912912912912812812812812712712712712612612612612512512512412412412412312312312312212212212212112112112112012012012011f11f11f11f11e11e11e11d11d11d11d11c11c11c11c11b11b11b11b11a11a11a11a1191191191191181181181181171171171161161161161151151151150d40d40d40d40a70a70a70a707407407407403d03d03d03d00400400400300300300300200200200211411411411411311311311311211211211211111111111111011011010f10f10f10f10e10e10e10e10d10d10d10d10c10c10c10c10b10b10b10b10a10a10a1091091091091081081081081071071071071061061061061051051051051041041041041031031031021021021021011011011011001001001000ff0ff0ff0ff0fe0fe0fe0fe0fd0fd0fd0fd0fc0fc0fc0fb0fb0fb0fb0fa0fa0fa0fa0f90f90f90f90d40d40d40d40a70a70a70a707407407407403d03d03d0040040040040030030030030020020020020010010010010f80f80f80f80f70f70f70f70f60f60f60f50f50f50f50f40f40f40f40f30f30f30f30f20f20f20f20f10f10f10f10f00f00f00f00ef0ef0ef0ee0ee0ee0ee0ed0ed0ed0ed0ec0ec0ec0ec0eb0eb0eb0eb0ea0ea0ea0ea0e90e90e90e80e80e80e80e70e70e70e70e60e60e60e60e50e50e50e50e40e40e40e40e30e30e30e30e20e20e20e10e10e10e10e00e00e00e00df0df0df0df0de0de0de0de0dd0dd0dd0dd0dc0dc0dc0dc0db0db0db0da0da0da0da0d90d90d90d90d80d80d80d80d70d70d70d70d60d60d60d60d50d50d50d50d40d40d40a70a70a70a707407407407403d03d03d03d0040040040040030030030030020020020020010010010000000000000d30d30d30d30d20d20d20d20d10d10d10d10d00d00d00d00cf0cf0cf0ce0ce0ce0ce0cd0cd0cd0cd0cc0cc0cc0cc0cb0cb0cb0cb0ca0ca0ca0ca0c90c90c90c90c80c80c80c70c70c70c70c60c60c60c60c50c50c50c50c40c40c40c40c30c30c30c30c20c20c20c20c10c10c10c00c00c00c00bf0bf0bf0bf0be0be0be0be0bd0bd0bd0bd0bc0bc0bc0bc0bb0bb0bb0bb0ba0ba0ba0b90b90b90b90b80b80b80b80b70b70b70b70b60b60b60b60b50b50b50b50b40b40b40b40b30b30b30b20b20b20b20b10b10b10b10b00b00b00b00af0af0af0af0ae0ae0ae0ae0ad0ad0ad0ad0ac0ac0ac0ab0ab0ab0ab0aa0aa0aa0aa0a90a90a90a90a80a80a80a80a70a70a70a707407407403d03d03d03d0040040040040030030030030020020020020010010010010000000000000a60a60a60a50a50a50a50a40a40a40a40a30a30a30a30a20a20a20a20a10a10a10a10a00a00a00a009f09f09f09e09e09e09e09d09d09d09d09c09c09c09c09b09b09b09b09a09a09a09a09909909909909809809809709709709709609609609609509509509509409409409409309309309309209209209209109109109009009009008f08f08f08f08e08e08e08e08d08d08d08d08c08c08c08c08b08b08b08a08a08a08a08908908908908808808808808708708708708608608608608508508508508408408408308308308308208208208208108108108108008008008007f07f07f07f07e07e07e07e07d07d07d07c07c07c07c07b07b07b07b07a07a07a07a07907907907907807807807807707707707707607607607507507507507407407407403d03d03d03d00400400400400300300300300200200200200100100100000000000007307307307307207207207207107107107107007007007006f06f06f06f06e06e06e06d06d06d06d06c06c06c06c06b06b06b06b06a06a06a06a06906906906906806806806706706706706606606606606506506506506406406406406306306306306206206206206106106106006006006005f05f05f05f05e05e05e05e05d05d05d05d05c05c05c05c05b05b05b05b05a05a05a05905905905905805805805805705705705705605605605605505505505505405405405405305305305205205205205105105105105005005005004f04f04f04f04e04e04e04e04d04d04d04d04c04c04c04b04b04b04b04a04a04a04a04904904904904804804804804704704704704604604604504504504504404404404404304304304304204204204204104104104104004004004003f03f03f03e03e03e03e03d03d03d03d00400400400400300300300300200200200200100100100100000000003c03c03c03c03b03b03b03b03a03a03a03a03903903903903803803803803703703703703603603603503503503503403403403403303303303303203203203203103103103103003003003002f02f02f02e02e02e02e02d02d02d02d02c02c02c02c02b02b02b02b02a02a02a02a02902902902902802802802702702702702602602602602502502502502402402402402302302302302202202202102102102102002002002001f01f01f01f01e01e01e01e01d01d01d01d01c01c01c01c01b01b01b01a01a01a01a01901901901901801801801801701701701701601601601601501501501501401401401301301301301201201201201101101101101001001001000f00f00f00f00e00e00e00e00d00d00d00c00c00c00c00b00b00b00b00a00a00a00a009009009009008008008008007007007007006006006005005005005004004004004003003003003002002002002001001001001000000000
theorem valid2_11 : checkProfile 2 {0,1,3} 323 data2_11 indices2_11 = true := by
  decide +kernel

def data2_12 : ℕ := 0x5a500000076800000000000000002d28000043bc0175a500000076800000050000000282d28001443bc01a5a5000000e9800000000000000002d28000043bc01a5a5000000768000000b0000000582d28002c43bc0205a5000000e98000000ac000000562d28002b43bc0205a500000155800000000000000002d28000043bc01f5a50000007680000011c0000008e2d28004743bc0225a5000000e9800000174000000ba2d28005d43bc0225a5000001558000001140000008a2d28004543bc0235a5000001b9800000000000000002d28000043bc0245a500000076800000198000000cc2d28006643bc01f5a5000000e9800000260000001302d28009843bc01d5a50000015580000025c0000012e2d28009743bc01f5a5000001b9800000190000000c82d28006443bc01e5a500000211800000000000000002d28000043bc0205a500000076800000220000001102d28008843bc01b5a5000000e9800000364000001b22d2800d943bc01b5a5000001558000003d0000001e82d2800f443bc0195a5000001b9800000364000001b22d2800d943bc01b5a500000211800000220000001102d28008843bc01b5a500000258800000000000000002d28000043bc01c5a50000007680000029c0000014e2d2800a743bc0175a5000000e9800000468000002342d28011a43bc0165a500000155800000548000002a42d28015243bc0165a5000001b9800000554000002aa2d28015543bc0185a50000021180000046c000002362d28011b43bc0175a5000002588000002a0000001502d2800a843bc0185a50000028f800000000000000002d28000043bc0185a500000000000000000000000002d28000043bc0ed5a50000007680000030c000001862d2800c343bc0135a5000000e9800000550000002a82d28015443bc0135a5000001558000006b80000035c2d2801ae43bc0145a5000001b9800000730000003982d2801cc43bc0135a5000002118000006c8000003642d2801b243bc0145a500000258800000558000002ac2d28015643bc0145a50000028f800000310000001882d2800c443bc0125a5000002b6000000000000000002d28000043bc0135a50000007680000036c000001b62d2800db43bc00f5a5000000e980000061c0000030e2d28018743bc00f5a5000001558000007f8000003fc2d2801fe43bc0105a5000001b98000008f80000047c2d28023e43bc0105a500000211800000904000004822d28024143bc0105a500000258800000810000004082d28020443bc00f5a50000028f800000628000003142d28018a43bc00e5a5000002b6000000370000001b82d2800dc43bc0105a5000000e98000006c8000003642d2801b243bc00c5a500000155800000910000004882d28024443bc00c5a5000001b9800000a88000005442d2802a243bc00c5a500000211800000b180000058c2d2802c643bc00c5a500000258800000a9c0000054e2d2802a743bc00b5a50000028f800000930000004982d28024c43bc00a5a5000002b60000006d0000003682d2801b443bc00c5a5000001558000009f8000004fc2d28027e43bc0085a5000001b9800000be0000005f02d2802f843bc0085a500000211800000ce8000006742d28033a43bc0085a500000258800000cf0000006782d28033c43bc0085a50000028f800000bf8000005fc2d2802fe43bc0075a5000002b6000000a10000005082d28028443bc0075a5000001b9800000cf80000067c2d28033e43bc0045a500000211800000e70000007382d28039c43bc0045a500000258800000ef0000007782d2803bc43bc0045a50000028f800000e780000073c2d28039e43bc0045a5000002b6000000d00000006802d28034043bc003
def indices2_12 : ℕ := 0x2202202202202202202202203e03e03e03e02202202202203d03d03d03d03c03c03c03c02202202203b03b03b03b03a03a03a03a03903903903902202202202203803803803803703703703703603603603503503503502202202202202202202202203e03e03e03e02202202202203d03d03d03d03c03c03c02202202202203b03b03b03b03a03a03a03a03903903903902202202202203803803803803703703703603603603603503503503502202202202203403403403403303303303303203203203203103103103003003003002202202202202202202202203e03e03e03e02202202202203d03d03d03c03c03c03c02202202202203b03b03b03b03a03a03a03a03903903903902202202202203803803803703703703703603603603603503503503502202202202203403403403403303303303303203203203103103103103003003003002202202202202f02f02f02f02e02e02e02e02d02d02d02d02c02c02c02b02b02b02b02a02a02a02a02202202202202202202202203e03e03e03e02202202202203d03d03d03c03c03c03c02202202202203b03b03b03b03a03a03a03a03903903903902202202203803803803803703703703703603603603603503503503502202202202203403403403403303303303203203203203103103103103003003003002202202202202f02f02f02f02e02e02e02e02d02d02d02c02c02c02c02b02b02b02b02a02a02a02a02202202202202902902902902802802802802702702702602602602602502502502502402402402402302302302302202202202202202202202203e03e03e02202202202203d03d03d03d03c03c03c03c02202202202203b03b03b03b03a03a03a03a03903903902202202202203803803803803703703703703603603603603503503503502202202203403403403403303303303303203203203203103103103103003003003002202202202202f02f02f02e02e02e02e02d02d02d02d02c02c02c02c02b02b02b02b02a02a02a02a02202202202202902902902802802802802702702702702602602602602502502502502402402402402302302302302202202202102102102102002002002001f01f01f01f01e01e01e01e01d01d01d01d01c01c01c01c01b01b01b01a01a01a01a02202202202203e03e03e03e02202202202203d03d03d03d03c03c03c02202202202203b03b03b03b03a03a03a03a03903903903902202202202203803803803803703703703603603603603503503503502202202202203403403403403303303303303203203203203103103103003003003002202202202202f02f02f02f02e02e02e02e02d02d02d02d02c02c02c02c02b02b02b02a02a02a02a02202202202202902902902902802802802802702702702702602602602602502502502402402402402302302302302202202202202102102102102002002002001f01f01f01f01e01e01e01d01d01d01d01c01c01c01c01b01b01b01b01a01a01a01a01901901901901801801801701701701701601601601601501501501501401401401401301301301301201201201202202202203d03d03d03d03c03c03c03c02202202202203b03b03b03b03a03a03a03a03903903903902202202203803803803803703703703703603603603603503503503502202202202203403403403403303303303203203203203103103103103003003003002202202202202f02f02f02f02e02e02e02e02d02d02d02c02c02c02c02b02b02b02b02a02a02a02a02202202202202902902902902802802802702702702702602602602602502502502502402402402402302302302302202202202202102102102002002002001f01f01f01f01e01e01e01e01d01d01d01d01c01c01c01c01b01b01b01b01a01a01a01901901901901801801801801701701701701601601601601501501501501401401401401301301301201201201201101101101101001001001000f00f00f00f00e00e00e00e00d00d00d00d00c00c00c00b00b00b00b02202202202203b03b03b03b03a03a03a03a03903903903902202202202203803803803703703703703603603603603503503503502202202202203403403403403303303303203203203203103103103103003003003002202202202202f02f02f02f02e02e02e02e02d02d02d02c02c02c02c02b02b02b02b02a02a02a02a02202202202202902902902902802802802802702702702602602602602502502502502402402402402302302302302202202202202102102102102002002001f01f01f01f01e01e01e01e01d01d01d01d01c01c01c01c01b01b01b01b01a01a01a01a01901901901801801801801701701701701601601601601501501501501401401401401301301301201201201201101101101101001001001000f00f00f00f00e00e00e00e00d00d00d00d00c00c00c00b00b00b00b00a00a00a00a00900900900900800800800800700700700700600600600600500500502202202202203803803803803703703703703603603603603503503503502202202202203403403403303303303303203203203203103103103103003003003002202202202202f02f02f02f02e02e02e02d02d02d02d02c02c02c02c02b02b02b02b02a02a02a02a02202202202202902902902902802802802702702702702602602602602502502502502402402402402302302302302202202202102102102102002002002001f01f01f01f01e01e01e01e01d01d01d01d01c01c01c01c01b01b01b01a01a01a01a01901901901901801801801801701701701701601601601601501501501501401401401301301301301201201201201101101101101001001001000f00f00f00f00e00e00e00e00d00d00d00c00c00c00c00b00b00b00b00a00a00a00a009009009009008008008008007007007007006006006005005005005004004004004003003003003002002002002001001001001000000000
theorem valid2_12 : checkProfile 2 {2,3} 63 data2_12 indices2_12 = true := by
  decide +kernel

def data2_13 : ℕ := 0x5a500000076800000000000000002d28000015ac0045a500000076800000050000000282d28001015ac0045a5000000e9800000000000000002d28000015ac0045a5000000768000000b0000000582d28002415ac0045a5000000e98000000ac000000562d28002315ac0045a500000155800000000000000002d28000015ac0045a500000000000000000000000002d28000015ac0135a50000007680000011c0000008e2d28003b15ac0045a5000000e9800000174000000ba2d28004d15ac0045a5000001558000001140000008a2d28003915ac0035a5000001b9800000000000000002d28000015ac0045a500000076800000000000000002d28000014680045a500000076800000050000000282d28000c14680045a5000000e9800000000000000002d28000014680035a5000000768000000b0000000582d28001c14680045a5000000e98000000ac000000562d28001b14680045a500000155800000000000000002d28000014680045a50000007680000011c0000008e2d28002f14680045a5000000e9800000174000000ba2d28003d14680035a5000001558000001140000008a2d28002e14680045a5000001b9800000000000000002d28000014680045a500000000000000000000000002d28000014680185a500000076800000198000000cc2d28004714680045a5000000e9800000260000001302d28006814680045a50000015580000025c0000012e2d28006814680045a5000001b9800000190000000c82d28004514680035a500000211800000000000000002d28000014680045a500000076800000000000000002d28000012b80045a500000076800000050000000282d28000812b80035a5000000e9800000000000000002d28000012b80045a5000000768000000b0000000582d28001412b80045a5000000e98000000ac000000562d28001312b80045a500000155800000000000000002d28000012b80045a50000007680000011c0000008e2d28002312b80035a5000000e9800000174000000ba2d28002e12b80045a5000001558000001140000008a2d28002212b80045a5000001b9800000000000000002d28000012b80045a500000076800000198000000cc2d28003712b80045a5000000e9800000260000001302d28005112b80045a50000015580000025c0000012e2d28005112b80035a5000001b9800000190000000c82d28003512b80045a500000211800000000000000002d28000012b80045a500000000000000000000000002d28000012b801c5a500000076800000220000001102d28004d12b80045a5000000e9800000364000001b22d28007c12b80045a5000001558000003d0000001e82d28008b12b80045a5000001b9800000364000001b22d28007c12b80035a500000211800000220000001102d28004d12b80045a500000258800000000000000002d28000012b80045a500000076800000000000000002d280000108c0045a500000076800000050000000282d280004108c0035a5000000e9800000000000000002d280000108c0045a5000000768000000b0000000582d28000c108c0045a5000000e98000000ac000000562d28000b108c0045a500000155800000000000000002d280000108c0045a50000007680000011c0000008e2d280017108c0045a5000000e9800000174000000ba2d28001f108c0045a5000001558000001140000008a2d280016108c0045a5000001b9800000000000000002d280000108c0045a500000076800000198000000cc2d280027108c0045a5000000e9800000260000001302d28003a108c0035a50000015580000025c0000012e2d28003a108c0045a5000001b9800000190000000c82d280025108c0045a500000211800000000000000002d280000108c0045a500000076800000220000001102d28003a108c0045a5000000e9800000364000001b22d28005d108c0045a5000001558000003d0000001e82d280068108c0035a5000001b9800000364000001b22d28005d108c0045a500000211800000220000001102d280039108c0045a500000258800000000000000002d280000108c0045a500000000000000000000000002d280000108c01f5a50000007680000029c0000014e2d28004d108c0045a5000000e9800000468000002342d280083108c0045a500000155800000548000002a42d28009d108c0035a5000001b9800000554000002aa2d28009f108c0045a50000021180000046c000002362d280084108c0045a5000002588000002a0000001502d28004d108c0045a50000028f800000000000000002d280000108c0045a500000076800000000000000002d2800000dd80035a500000076800000050000000282d2800000dd80045a5000000e9800000000000000002d2800000dd80045a5000000768000000b0000000582d2800040dd80045a5000000e98000000ac000000562d2800040dd80045a500000155800000000000000002d2800000dd80035a50000007680000011c0000008e2d28000b0dd80045a5000000e9800000174000000ba2d2800100dd80045a5000001558000001140000008a2d28000b0dd80045a5000001b9800000000000000002d2800000dd80045a500000076800000198000000cc2d2800170dd80045a5000000e9800000260000001302d2800230dd80045a50000015580000025c0000012e2d2800230dd80045a5000001b9800000190000000c82d2800170dd80045a500000211800000000000000002d2800000dd80045a500000076800000220000001102d2800260dd80035a5000000e9800000364000001b22d28003e0dd80045a5000001558000003d0000001e82d2800450dd80045a5000001b9800000364000001b22d28003f0dd80045a500000211800000220000001102d2800270dd80045a500000258800000000000000002d2800000dd80045a50000007680000029c0000014e2d2800360dd80035a5000000e9800000468000002342d28005c0dd80045a500000155800000548000002a42d28006e0dd80045a5000001b9800000554000002aa2d2800710dd80045a50000021180000046c000002362d28005e0dd80045a5000002588000002a0000001502d2800370dd80045a50000028f800000000000000002d2800000dd80045a500000000000000000000000002d2800000dd80225a50000007680000030c000001862d2800460dd80045a5000000e9800000550000002a82d28007c0dd80045a5000001558000006b80000035c2d28009b0dd80045a5000001b9800000730000003982d2800a80dd80045a5000002118000006c8000003642d2800a00dd80045a500000258800000558000002ac2d28007d0dd80045a50000028f800000310000001882d2800470dd80035a5000002b6000000000000000002d2800000dd80045a500000076800000000000000002d2800000ab40045a500000076800000050000000282d2800000ab40045a5000000e9800000000000000002d2800000ab40035a5000000768000000b0000000582d2800000ab40045a5000000e98000000ac000000562d2800000ab40045a500000155800000000000000002d2800000ab40045a50000007680000011c0000008e2d2800030ab40045a5000000e9800000174000000ba2d2800040ab40035a5000001558000001140000008a2d2800040ab40045a5000001b9800000000000000002d2800000ab40045a500000076800000198000000cc2d28000b0ab40045a5000000e9800000260000001302d28000f0ab40045a50000015580000025c0000012e2d2800100ab40045a5000001b9800000190000000c82d28000c0ab40035a500000211800000000000000002d2800000ab40045a500000076800000220000001102d2800160ab40045a5000000e9800000364000001b22d2800220ab40045a5000001558000003d0000001e82d2800270ab40045a5000001b9800000364000001b22d2800240ab40045a500000211800000220000001102d2800180ab40035a500000258800000000000000002d2800000ab40045a50000007680000029c0000014e2d2800220ab40045a5000000e9800000468000002342d2800380ab40045a500000155800000548000002a42d2800440ab40045a5000001b9800000554000002aa2d2800470ab40045a50000021180000046c000002362d28003c0ab40035a5000002588000002a0000001502d2800240ab40045a50000028f800000000000000002d2800000ab40045a500000000000000000000000002d2800000ab40205a50000007680000030c000001862d28002e0ab40045a5000000e9800000550000002a82d2800500ab40045a5000001558000006b80000035c2d2800650ab40045a5000001b9800000730000003982d28006e0ab40035a5000002118000006c8000003642d28006b0ab40045a500000258800000558000002ac2d2800540ab40045a50000028f800000310000001882d2800300ab40045a5000002b6000000000000000002d2800000ab40045a50000007680000036c000001b62d28003a0ab40045a5000000e980000061c0000030e2d2800680ab40035a5000001558000007f8000003fc2d2800870ab40045a5000001b98000008f80000047c2d28009a0ab40045a500000211800000904000004822d28009e0ab40045a500000258800000810000004082d28008f0ab40045a50000028f800000628000003142d28006c0ab40045a5000002b6000000370000001b82d28003c0ab40045a500000076800000050000000282d28000007480045a5000000e9800000000000000002d28000007480045a5000000768000000b0000000582d28000007480045a5000000e98000000ac000000562d28000007480045a500000155800000000000000002d28000007480045a50000007680000011c0000008e2d28000007480045a5000000e9800000174000000ba2d28000007480045a5000001558000001140000008a2d28000007480045a5000001b9800000000000000002d28000007480045a500000076800000198000000cc2d28000407480045a5000000e9800000260000001302d28000407480035a50000015580000025c0000012e2d28000407480045a5000001b9800000190000000c82d28000407480045a500000211800000000000000002d28000007480045a500000076800000220000001102d28000c07480045a5000000e9800000364000001b22d28000f07480045a5000001558000003d0000001e82d28001007480035a5000001b9800000364000001b22d28001007480045a500000211800000220000001102d28000c07480045a500000258800000000000000002d28000007480045a50000007680000029c0000014e2d28001407480045a5000000e9800000468000002342d28001e07480035a500000155800000548000002a42d28002207480045a5000001b9800000554000002aa2d28002407480045a50000021180000046c000002362d28002007480045a5000002588000002a0000001502d28001407480045a50000028f800000000000000002d28000007480045a500000000000000000000000002d280000074801a5a50000007680000030c000001862d28001c07480035a5000000e9800000550000002a82d28002e07480045a5000001558000006b80000035c2d28003807480045a5000001b9800000730000003982d28003d07480045a5000002118000006c8000003642d28003c07480045a500000258800000558000002ac2d28003007480045a50000028f800000310000001882d28001c07480045a5000002b6000000000000000002d28000007480035a50000007680000036c000001b62d28002407480045a5000000e980000061c0000030e2d28003e07480045a5000001558000007f8000003fc2d28004f07480045a5000001b98000008f80000047c2d28005a07480045a500000211800000904000004822d28005d07480045a500000258800000810000004082d28005407480045a50000028f800000628000003142d28004007480035a5000002b6000000370000001b82d28002407480045a5000000e98000006c8000003642d28004e07480045a500000155800000910000004882d28006607480045a5000001b9800000a88000005442d28007907480045a500000211800000b180000058c2d28008207480045a500000258800000a9c0000054e2d28007d07480045a50000028f800000930000004982d28006c07480035a5000002b60000006d0000003682d28004f07480045a5000000768000000b0000000582d28000003ac0045a5000000e98000000ac000000562d28000003ac0045a500000155800000000000000002d28000003ac0045a50000007680000011c0000008e2d28000003ac0035a5000000e9800000174000000ba2d28000003ac0045a5000001558000001140000008a2d28000003ac0045a5000001b9800000000000000002d28000003ac0045a500000076800000198000000cc2d28000003ac0045a5000000e9800000260000001302d28000003ac0035a50000015580000025c0000012e2d28000003ac0045a5000001b9800000190000000c82d28000003ac0045a500000211800000000000000002d28000003ac0045a500000076800000220000001102d28000403ac0045a5000000e9800000364000001b22d28000403ac0045a5000001558000003d0000001e82d28000403ac0035a5000001b9800000364000001b22d28000403ac0045a500000211800000220000001102d28000403ac0045a500000258800000000000000002d28000003ac0045a50000007680000029c0000014e2d28000803ac0045a5000000e9800000468000002342d28000b03ac0045a500000155800000548000002a42d28000c03ac0035a5000001b9800000554000002aa2d28000c03ac0045a50000021180000046c000002362d28000c03ac0045a5000002588000002a0000001502d28000803ac0045a50000028f800000000000000002d28000003ac0045a500000000000000000000000002d28000003ac0185a50000007680000030c000001862d28000c03ac0045a5000000e9800000550000002a82d28001303ac0035a5000001558000006b80000035c2d28001603ac0045a5000001b9800000730000003982d28001803ac0045a5000002118000006c8000003642d28001803ac0045a500000258800000558000002ac2d28001403ac0045a50000028f800000310000001882d28000c03ac0045a5000002b6000000000000000002d28000003ac0045a50000007680000036c000001b62d28001003ac0035a5000000e980000061c0000030e2d28001b03ac0045a5000001558000007f8000003fc2d28002103ac0045a5000001b98000008f80000047c2d28002603ac0045a500000211800000904000004822d28002803ac0045a500000258800000810000004082d28002403ac0045a50000028f800000628000003142d28001c03ac0035a5000002b6000000370000001b82d28001003ac0045a5000000e98000006c8000003642d28002303ac0045a500000155800000910000004882d28002d03ac0045a5000001b9800000a88000005442d28003503ac0045a500000211800000b180000058c2d28003a03ac0045a500000258800000a9c0000054e2d28003803ac0045a50000028f800000930000004982d28003003ac0035a5000002b60000006d0000003682d28002303ac0045a5000001558000009f8000004fc2d28003903ac0045a5000001b9800000be0000005f02d28004503ac0045a500000211800000ce8000006742d28004d03ac0045a500000258800000cf0000006782d28004e03ac0045a50000028f800000bf8000005fc2d28004703ac0045a5000002b6000000a10000005082d28003b03ac0035a50000007680000011c0000008e2d28000000000045a5000000e9800000174000000ba2d28000000000045a5000001558000001140000008a2d28000000000045a5000001b9800000000000000002d28000000000045a500000076800000198000000cc2d28000000000035a5000000e9800000260000001302d28000000000045a50000015580000025c0000012e2d28000000000045a5000001b9800000190000000c82d28000000000045a500000211800000000000000002d28000000000045a500000076800000220000001102d28000000000045a5000000e9800000364000001b22d28000000000035a5000001558000003d0000001e82d28000000000045a5000001b9800000364000001b22d28000000000045a500000211800000220000001102d28000000000045a500000258800000000000000002d28000000000045a50000007680000029c0000014e2d28000000000045a5000000e9800000468000002342d28000000000035a500000155800000548000002a42d28000000000045a5000001b9800000554000002aa2d28000000000045a50000021180000046c000002362d28000000000045a5000002588000002a0000001502d28000000000045a50000028f800000000000000002d28000000000045a500000000000000000000000002d28000000000135a50000007680000030c000001862d28000000000045a5000000e9800000550000002a82d28000000000045a5000001558000006b80000035c2d28000000000045a5000001b9800000730000003982d28000000000045a5000002118000006c8000003642d28000000000045a500000258800000558000002ac2d28000000000045a50000028f800000310000001882d28000000000035a5000002b6000000000000000002d28000000000045a50000007680000036c000001b62d28000000000045a5000000e980000061c0000030e2d28000000000045a5000001558000007f8000003fc2d28000000000045a5000001b98000008f80000047c2d28000000000045a500000211800000904000004822d28000000000045a500000258800000810000004082d28000000000035a50000028f800000628000003142d28000000000045a5000002b6000000370000001b82d28000000000045a5000000e98000006c8000003642d28000000000045a500000155800000910000004882d28000000000045a5000001b9800000a88000005442d28000000000045a500000211800000b180000058c2d28000000000045a500000258800000a9c0000054e2d28000000000035a50000028f800000930000004982d28000000000045a5000002b60000006d0000003682d28000000000045a5000001558000009f8000004fc2d28000000000045a5000001b9800000be0000005f02d28000000000045a500000211800000ce8000006742d28000000000045a500000258800000cf0000006782d28000000000045a50000028f800000bf8000005fc2d28000000000035a5000002b6000000a10000005082d28000000000045a5000001b9800000cf80000067c2d28000000000045a500000211800000e70000007382d28000000000045a500000258800000ef0000007782d28000000000045a50000028f800000e780000073c2d28000000000045a5000002b6000000d00000006802d2800000000003
def indices2_13 : ℕ := 0x13c13c13c13c13c13c13c13c14214214214213c13c13c13c14114114114114014014014013c13c13c13f13f13f13f13e13e13e13e13d13d13d13d13c13c13c13c13b13b13b13b13a13a13a13a13913913913813813813812d12d12d12d12d12d12d12d13713713713712d12d12d12d13613613613613513513512d12d12d12d13413413413413313313313313213213213212d12d12d12d13113113113113013013012f12f12f12f12e12e12e12e12d12d12d12d12c12c12c12c12b12b12b12b12a12a12a12a12912912912812812812811811811811811811811811812712712712711811811811812612612612512512512511811811811812412412412412312312312312212212212211811811811812112112112012012012011f11f11f11f11e11e11e11e11811811811811d11d11d11d11c11c11c11c11b11b11b11a11a11a11a1191191191191181181181181171171171171161161161161151151151151141141141131131131131121121121120fc0fc0fc0fc0fc0fc0fc0fc1111111111110fc0fc0fc0fc11011011010f10f10f10f0fc0fc0fc0fc10e10e10e10e10d10d10d10d10c10c10c10c0fc0fc0fc10b10b10b10b10a10a10a10a1091091091091081081081080fc0fc0fc0fc1071071071071061061061051051051051041041041041031031031030fc0fc0fc0fc1021021021021011011011011001001000ff0ff0ff0ff0fe0fe0fe0fe0fd0fd0fd0fd0fc0fc0fc0fc0fb0fb0fb0fb0fa0fa0fa0fa0f90f90f90f80f80f80f80f70f70f70f70f60f60f60f60f50f50f50f50d80d80d80d80d80d80d80d80f40f40f40d80d80d80d80f30f30f30f30f20f20f20f20d80d80d80d80f10f10f10f10f00f00f00f00ef0ef0ef0d80d80d80d80ee0ee0ee0ee0ed0ed0ed0ed0ec0ec0ec0ec0eb0eb0eb0eb0d80d80d80ea0ea0ea0ea0e90e90e90e90e80e80e80e80e70e70e70e70e60e60e60e60d80d80d80d80e50e50e50e40e40e40e40e30e30e30e30e20e20e20e20e10e10e10e10e00e00e00e00d80d80d80d80df0df0df0de0de0de0de0dd0dd0dd0dd0dc0dc0dc0dc0db0db0db0db0da0da0da0da0d90d90d90d90d80d80d80d70d70d70d70d60d60d60d60d50d50d50d50d40d40d40d40d30d30d30d30d20d20d20d20d10d10d10d00d00d00d00b30b30b30b30cf0cf0cf0cf0b30b30b30b30ce0ce0ce0ce0cd0cd0cd0b30b30b30b30cc0cc0cc0cc0cb0cb0cb0cb0ca0ca0ca0ca0b30b30b30b30c90c90c90c90c80c80c80c70c70c70c70c60c60c60c60b30b30b30b30c50c50c50c50c40c40c40c40c30c30c30c30c20c20c20c10c10c10c10b30b30b30b30c00c00c00c00bf0bf0bf0bf0be0be0be0be0bd0bd0bd0bd0bc0bc0bc0bb0bb0bb0bb0b30b30b30b30ba0ba0ba0ba0b90b90b90b90b80b80b80b80b70b70b70b70b60b60b60b50b50b50b50b40b40b40b40b30b30b30b30b20b20b20b20b10b10b10b10b00b00b00b00af0af0af0ae0ae0ae0ae0ad0ad0ad0ad0ac0ac0ac0ac0ab0ab0ab0ab0aa0aa0aa0aa0a90a90a90a80a80a80a80a70a70a70a70a60a60a60a60a50a50a50a50a40a40a40a40a30a30a30a30870870870a20a20a20a20a10a10a10a10870870870870a00a00a00a009f09f09f09f09e09e09e09e08708708709d09d09d09d09c09c09c09c09b09b09b09b09a09a09a09a08708708708709909909909909809809809709709709709609609609609509509509508708708708709409409409409309309309309209209209109109109109009009009008f08f08f08f08708708708708e08e08e08e08d08d08d08c08c08c08c08b08b08b08b08a08a08a08a08908908908908808808808808708708708708608608608508508508508408408408408308308308308208208208208108108108108008008008007f07f07f07e07e07e07e07d07d07d07d07c07c07c07c07b07b07b07b07a07a07a07a07907907907907807807807707707707707607607607607507507507507407407407407307307307307207207207207107107107007007007005605605605606f06f06f06f06e06e06e06e06d06d06d06d05605605605606c06c06c06b06b06b06b06a06a06a06a06906906906905605605605606806806806806706706706606606606606506506506506406406406405605605605606306306306306206206206206106106106006006006005f05f05f05f05e05e05e05e05605605605605d05d05d05d05c05c05c05c05b05b05b05a05a05a05a05905905905905805805805805705705705705605605605605505505505505405405405305305305305205205205205105105105105005005005004f04f04f04f04e04e04e04e04d04d04d04c04c04c04c04b04b04b04b04a04a04a04a04904904904904804804804804704704704604604604604504504504504404404404404304304304304204204204204104104104104004004003f03f03f03f03e03e03e03e03d03d03d03d03c03c03c03c03b03b03b03b03a03a03a03a03903903902202202202203803803803803703703703703603603603603503503503502202202202203403403403303303303303203203203203103103103103003003003002202202202202f02f02f02f02e02e02e02d02d02d02d02c02c02c02c02b02b02b02b02a02a02a02a02202202202202902902902902802802802702702702702602602602602502502502502402402402402302302302302202202202102102102102002002002001f01f01f01f01e01e01e01e01d01d01d01d01c01c01c01c01b01b01b01a01a01a01a01901901901901801801801801701701701701601601601601501501501501401401401301301301301201201201201101101101101001001001000f00f00f00f00e00e00e00e00d00d00d00c00c00c00c00b00b00b00b00a00a00a00a009009009009008008008008007007007007006006006005005005005004004004004003003003003002002002002001001001001000000000
theorem valid2_13 : checkProfile 2 {0,2,3} 323 data2_13 indices2_13 = true := by
  decide +kernel

def data2_14 : ℕ := 0x5a50000007680000005000000000000000002d2800b5a5000000768000000b000000000000000002d2800c5a5000000e98000000ac00000000000000002d2800c5a50000007680000011c00000000000000002d2800b5a5000000e980000017400000000000000002d2800b5a50000015580000011400000000000000002d2800b5a50000007680000019800000000000000002d280085a5000000e980000026000000000000000002d280085a50000015580000025c00000000000000002d280075a5000001b980000019000000000000000002d280075a50000007680000022000000000000000002d280045a5000000e980000036400000000000000002d280045a5000001558000003d000000000000000002d280045a5000001b980000036400000000000000002d280035a50000021180000022000000000000000002d280045a50000007680000005000000008000000042d280035a5000000768000000b000000008000000042d280045a5000000e98000000ac00000008000000042d280045a50000007680000011c00000008000000042d280045a5000000e980000017400000008000000042d280045a50000015580000011400000008000000042d280045a50000007680000019800000006000000032d280045a5000000e980000026000000008000000042d280035a50000015580000025c00000008000000042d280045a5000001b980000019000000008000000042d280045a50000007680000022000000008000000042d280045a5000000e980000036400000008000000042d280045a5000001558000003d000000008000000042d280035a5000001b980000036400000006000000032d280045a50000021180000022000000008000000042d280045a50000007680000029c00000000000000002d280045a5000000e980000046800000000000000002d280045a50000015580000054800000000000000002d280035a5000001b980000055400000000000000002d280045a50000021180000046c00000000000000002d280045a5000002588000002a000000000000000002d280045a50000007680000005000000010000000082d280045a5000000768000000b0000000180000000c2d280045a5000000e98000000ac000000180000000c2d280045a50000007680000011c000000180000000c2d280045a5000000e980000017400000020000000102d280045a500000155800000114000000160000000b2d280045a500000076800000198000000160000000b2d280045a5000000e980000026000000020000000102d280045a50000015580000025c00000020000000102d280045a5000001b9800000190000000180000000c2d280045a500000076800000220000000160000000b2d280035a5000000e98000003640000001e0000000f2d280045a5000001558000003d00000001e0000000f2d280045a5000001b98000003640000001e0000000f2d280045a500000211800000220000000180000000c2d280045a50000007680000029c00000010000000082d280035a5000000e9800000468000000180000000c2d280045a500000155800000548000000180000000c2d280045a5000001b9800000554000000160000000b2d280045a50000021180000046c000000140000000a2d280045a5000002588000002a000000010000000082d280045a50000007680000030c00000000000000002d280045a5000000e980000055000000000000000002d280045a5000001558000006b800000000000000002d280045a5000001b980000073000000000000000002d280045a5000002118000006c800000000000000002d280045a50000025880000055800000000000000002d280045a50000028f80000031000000000000000002d280035a50000007680000000000000000000000002d280175a500000076800000050000000180000000c2d280045a5000000768000000b000000028000000142d280045a5000000e98000000ac00000028000000142d280045a50000007680000011c00000030000000182d280045a5000000e98000001740000003e0000001f2d280035a5000001558000001140000002e000000172d280045a5000000768000001980000002e000000172d280045a5000000e980000026000000048000000242d280045a50000015580000025c00000046000000232d280045a5000001b98000001900000002e000000172d280035a5000000768000002200000002e000000172d280045a5000000e980000036400000044000000222d280045a5000001558000003d00000004e000000272d280045a5000001b980000036400000046000000232d280045a50000021180000022000000030000000182d280035a50000007680000029c00000026000000132d280045a5000000e98000004680000003e0000001f2d280045a50000015580000054800000044000000222d280045a5000001b980000055400000042000000212d280045a50000021180000046c0000003c0000001e2d280035a5000002588000002a000000028000000142d280045a50000007680000030c000000180000000c2d280045a5000000e980000055000000028000000142d280045a5000001558000006b800000030000000182d280045a5000001b98000007300000002e000000172d280035a5000002118000006c80000002a000000152d280045a50000025880000055800000024000000122d280045a50000028f800000310000000180000000c2d280045a50000007680000036c00000000000000002d280045a5000000e980000061c00000000000000002d280035a5000001558000007f800000000000000002d280045a5000001b98000008f800000000000000002d280045a50000021180000090400000000000000002d280045a50000025880000081000000000000000002d280045a50000028f80000062800000000000000002d280045a5000002b600000037000000000000000002d280045a50000007680000005000000020000000102d280045a5000000e980000000000000000000000002d2801a5a5000000768000000b0000000380000001c2d280045a5000000e98000000ac000000380000001c2d280045a50000007680000011c00000048000000242d280045a5000000e98000001740000005c0000002e2d280045a50000015580000011400000046000000232d280045a5000000768000001980000004e000000272d280045a5000000e9800000260000000760000003b2d280035a50000015580000025c000000740000003a2d280045a5000001b98000001900000004e000000272d280045a5000000768000002200000004c000000262d280045a5000000e98000003640000007c0000003e2d280045a5000001558000003d00000008c000000462d280035a5000001b98000003640000007c0000003e2d280045a5000002118000002200000004e000000272d280045a50000007680000029c00000046000000232d280045a5000000e9800000468000000740000003a2d280035a50000015580000054800000088000000442d280045a5000001b98000005540000008a000000452d280045a50000021180000046c000000740000003a2d280045a5000002588000002a000000048000000242d280045a50000007680000030c000000360000001b2d280035a5000000e98000005500000005e0000002f2d280045a5000001558000006b8000000740000003a2d280045a5000001b9800000730000000760000003b2d280045a5000002118000006c80000006e000000372d280045a5000002588000005580000005c0000002e2d280045a50000028f800000310000000380000001c2d280045a50000007680000036c00000020000000102d280045a5000000e980000061c000000380000001c2d280045a5000001558000007f800000048000000242d280045a5000001b98000008f80000004c000000262d280045a5000002118000009040000004a000000252d280045a50000025880000081000000042000000212d280045a50000028f800000628000000340000001a2d280035a5000002b600000037000000020000000102d280045a5000000e98000006c800000000000000002d280045a50000015580000091000000000000000002d280045a5000001b9800000a8800000000000000002d280045a500000211800000b1800000000000000002d280045a500000258800000a9c00000000000000002d280045a50000028f80000093000000000000000002d280035a5000002b60000006d000000000000000002d280045a5000000768000000b000000048000000242d280045a5000000e98000000ac00000046000000232d280045a50000015580000000000000000000000002d2801f5a50000007680000011c00000060000000302d280035a5000000e98000001740000007c0000003e2d280045a5000001558000001140000005e0000002f2d280045a5000000768000001980000006e000000372d280045a5000000e9800000260000000a4000000522d280035a50000015580000025c000000a2000000512d280045a5000001b98000001900000006c000000362d280045a500000076800000220000000740000003a2d280045a5000000e9800000364000000ba0000005d2d280045a5000001558000003d0000000d2000000692d280035a5000001b9800000364000000ba0000005d2d280045a500000211800000220000000760000003b2d280045a50000007680000029c0000006a000000352d280045a5000000e9800000468000000ba0000005d2d280045a500000155800000548000000de0000006f2d280035a5000001b9800000554000000e0000000702d280045a50000021180000046c000000ba0000005d2d280045a5000002588000002a00000006e000000372d280045a50000007680000030c0000005e0000002f2d280045a5000000e9800000550000000a2000000512d280035a5000001558000006b8000000d0000000682d280045a5000001b9800000730000000da0000006d2d280045a5000002118000006c8000000ce000000672d280045a500000258800000558000000a4000000522d280045a50000028f80000031000000060000000302d280045a50000007680000036c00000046000000232d280035a5000000e980000061c0000007c0000003e2d280045a5000001558000007f8000000a4000000522d280045a5000001b98000008f8000000b40000005a2d280045a500000211800000904000000b2000000592d280045a5000002588000008100000009e0000004f2d280045a50000028f8000006280000007c0000003e2d280035a5000002b600000037000000048000000242d280045a5000000e98000006c800000048000000242d280045a50000015580000091000000060000000302d280045a5000001b9800000a880000006c000000362d280045a500000211800000b1800000070000000382d280045a500000258800000a9c0000006a000000352d280045a50000028f8000009300000005a0000002d2d280035a5000002b60000006d000000042000000212d280045a5000001558000009f800000000000000002d280045a5000001b9800000be000000000000000002d280045a500000211800000ce800000000000000002d280045a500000258800000cf000000000000000002d280045a50000028f800000bf800000000000000002d280045a5000002b6000000a1000000000000000002d280035a50000007680000011c000000780000003c2d280045a5000000e98000001740000009a0000004d2d280045a50000015580000011400000072000000392d280045a5000001b980000000000000000000000002d280245a5000000768000001980000008e000000472d280035a5000000e9800000260000000d40000006a2d280045a50000015580000025c000000d2000000692d280045a5000001b98000001900000008c000000462d280045a50000021180000000000000000000000002d280205a5000000768000002200000009c0000004e2d280045a5000000e9800000364000000f80000007c2d280035a5000001558000003d0000001160000008b2d280045a5000001b9800000364000000f60000007b2d280045a5000002118000002200000009c0000004e2d280045a50000025880000000000000000000000002d2801c5a50000007680000029c0000009a0000004d2d280045a5000000e980000046800000108000000842d280035a5000001558000005480000013c0000009e2d280045a5000001b98000005540000013e0000009f2d280045a50000021180000046c00000106000000832d280045a5000002588000002a00000009e0000004f2d280045a50000028f80000000000000000000000002d280185a50000000000000000000000000000000002d280ed5a50000007680000030c0000008a000000452d280045a5000000e9800000550000000f60000007b2d280045a5000001558000006b80000013c0000009e2d280045a5000001b980000073000000150000000a82d280045a5000002118000006c80000013c0000009e2d280045a500000258800000558000000f80000007c2d280045a50000028f8000003100000008e000000472d280035a5000002b600000000000000000000000002d280135a50000007680000036c000000760000003b2d280045a5000000e980000061c000000d0000000682d280045a5000001558000007f8000001160000008b2d280045a5000001b98000008f8000001380000009c2d280045a500000211800000904000001360000009b2d280045a500000258800000810000001140000008a2d280035a50000028f800000628000000d40000006a2d280045a5000002b6000000370000000780000003c2d280045a5000000e98000006c80000009c0000004e2d280045a500000155800000910000000d2000000692d280045a5000001b9800000a88000000f40000007a2d280045a500000211800000b18000000fe0000007f2d280045a500000258800000a9c000000f2000000792d280035a50000028f800000930000000ce000000672d280045a5000002b60000006d00000009a0000004d2d280045a5000001558000009f8000000760000003b2d280045a5000001b9800000be00000008c000000462d280045a500000211800000ce8000000980000004c2d280045a500000258800000cf0000000980000004c2d280045a50000028f800000bf80000008a000000452d280035a5000002b6000000a1000000070000000382d280045a5000001b9800000cf800000000000000002d280045a500000211800000e7000000000000000002d280045a500000258800000ef000000000000000002d280045a50000028f800000e7800000000000000002d280045a5000002b6000000d0000000000000000002d28003
def indices2_14 : ℕ := 0x220220220220220220220220ba0ba0ba0ba0220220220220fa0fa0fa0fa0940940940940220220220f90f90f90f90f80f80f80f80670670670670220220220220f70f70f70f70f60f60f60f60f50f50f50350350350350220220220220220220220220ba0ba0ba0ba0220220220220fa0fa0fa0fa0940940940220220220220f90f90f90f90f80f80f80f80670670670670220220220220f70f70f70f70f60f60f60f50f50f50f50350350350350220220220220f40f40f40f40f30f30f30f30f20f20f20f20f10f10f10300300300300220220220220220220220220ba0ba0ba0ba0220220220220fa0fa0fa0940940940940220220220220f90f90f90f90f80f80f80f80670670670670220220220220f70f70f70f60f60f60f60f50f50f50f50350350350350220220220220f40f40f40f40f30f30f30f30f20f20f20f10f10f10f10300300300300220220220220f00f00f00f00ef0ef0ef0ef0ee0ee0ee0ee0ed0ed0ed0ec0ec0ec0ec02a02a02a02a0220220220220220220220220ba0ba0ba0ba0220220220220eb0eb0eb0940940940940220220220220ea0ea0ea0ea0e90e90e90e90670670670670220220220e80e80e80e80e70e70e70e70e60e60e60e60350350350350220220220220e50e50e50e50e40e40e40e30e30e30e30e20e20e20e20300300300300220220220220e10e10e10e10e00e00e00e00df0df0df0de0de0de0de0dd0dd0dd0dd02a02a02a02a0220220220220dc0dc0dc0dc0db0db0db0db0da0da0da0d90d90d90d90d80d80d80d80d70d70d70d70230230230230220220220220220220220220ba0ba0ba0220220220220d60d60d60d60940940940940220220220220d50d50d50d50d40d40d40d40670670670220220220220d30d30d30d30d20d20d20d20d10d10d10d10350350350350220220220d00d00d00d00cf0cf0cf0cf0ce0ce0ce0ce0cd0cd0cd0cd0300300300300220220220220cc0cc0cc0cb0cb0cb0cb0ca0ca0ca0ca0c90c90c90c90c80c80c80c802a02a02a02a0220220220220c70c70c70c60c60c60c60c50c50c50c50c40c40c40c40c30c30c30c30c20c20c20c20230230230230220220220c10c10c10c10c00c00c00c00bf0bf0bf0bf0be0be0be0be0bd0bd0bd0bd0bc0bc0bc0bc0bb0bb0bb01a01a01a01a0220220220220ba0ba0ba0ba0220220220220b90b90b90b90940940940220220220220b80b80b80b80b70b70b70b70670670670670220220220220b60b60b60b60b50b50b50b40b40b40b40350350350350220220220220b30b30b30b30b20b20b20b20b10b10b10b10b00b00b00300300300300220220220220af0af0af0af0ae0ae0ae0ae0ad0ad0ad0ad0ac0ac0ac0ac0ab0ab0ab02a02a02a02a0220220220220aa0aa0aa0aa0a90a90a90a90a80a80a80a80a70a70a70a70a60a60a60a50a50a50a50230230230230220220220220a40a40a40a40a30a30a30a30a20a20a20a20a10a10a10a00a00a00a009f09f09f09f09e09e09e09e01a01a01a01a09d09d09d09d09c09c09c09b09b09b09b09a09a09a09a09909909909909809809809809709709709709609609609602202202209509509509509409409409402202202202209309309309309209209209206706706706702202202209109109109109009009009008f08f08f08f03503503503502202202202208e08e08e08e08d08d08d08c08c08c08c08b08b08b08b03003003003002202202202208a08a08a08a08908908908908808808808708708708708608608608602a02a02a02a02202202202208508508508508408408408308308308308208208208208108108108108008008008002302302302302202202202207f07f07f07e07e07e07e07d07d07d07d07c07c07c07c07b07b07b07b07a07a07a07a07907907907901a01a01a07807807807807707707707707607607607607507507507507407407407407307307307307207207207107107107107007007007006f06f06f06f06e06e06e06e06d06d06d06d06c06c06c06c06b06b06b06a06a06a06a02202202202206906906906906806806806806706706706702202202202206606606606506506506506406406406403503503503502202202202206306306306306206206206106106106106006006006003003003003002202202202205f05f05f05f05e05e05e05e05d05d05d05c05c05c05c05b05b05b05b02a02a02a02a02202202202205a05a05a05a05905905905905805805805705705705705605605605605505505505502302302302302202202202205405405405405305305305205205205205105105105105005005005004f04f04f04f04e04e04e04e01a01a01a01a04d04d04d04c04c04c04c04b04b04b04b04a04a04a04a04904904904904804804804804704704704604604604604504504504504404404404404304304304304204204204204104104104104004004003f03f03f03f03e03e03e03e03d03d03d03d03c03c03c03c03b03b03b03b03a03a03a03a03903903902202202202203803803803803703703703703603603603603503503503502202202202203403403403303303303303203203203203103103103103003003003002202202202202f02f02f02f02e02e02e02d02d02d02d02c02c02c02c02b02b02b02b02a02a02a02a02202202202202902902902902802802802702702702702602602602602502502502502402402402402302302302302202202202102102102102002002002001f01f01f01f01e01e01e01e01d01d01d01d01c01c01c01c01b01b01b01a01a01a01a01901901901901801801801801701701701701601601601601501501501501401401401301301301301201201201201101101101101001001001000f00f00f00f00e00e00e00e00d00d00d00c00c00c00c00b00b00b00b00a00a00a00a009009009009008008008008007007007007006006006005005005005004004004004003003003003002002002002001001001001000000000
theorem valid2_14 : checkProfile 2 {1,2,3} 251 data2_14 indices2_14 = true := by
  decide +kernel

def data2_15 : ℕ := 0x5a5000000768000000500000000000000000000000b5a5000000768000000b00000000000000000000000c5a5000000e98000000ac0000000000000000000000c5a50000007680000011c0000000000000000000000b5a5000000e98000001740000000000000000000000b5a5000001558000001140000000000000000000000b5a500000076800000198000000000000000000000085a5000000e9800000260000000000000000000000085a50000015580000025c000000000000000000000075a5000001b9800000190000000000000000000000075a500000076800000220000000000000000000000045a5000000e9800000364000000000000000000000045a5000001558000003d0000000000000000000000045a5000001b9800000364000000000000000000000035a500000211800000220000000000000000000000045a500000076800000050000000080000000000000035a5000000768000000b0000000080000000000000045a5000000e98000000ac000000080000000000000045a50000007680000011c000000080000000000000045a5000000e9800000174000000080000000000000045a500000155800000114000000080000000000000045a500000076800000198000000060000000000000045a5000000e9800000260000000080000000000000035a50000015580000025c000000080000000000000045a5000001b9800000190000000080000000000000045a500000076800000220000000080000000000000045a5000000e9800000364000000080000000000000045a5000001558000003d0000000080000000000000035a5000001b9800000364000000060000000000000045a500000211800000220000000080000000000000045a50000007680000029c000000000000000000000045a5000000e9800000468000000000000000000000045a500000155800000548000000000000000000000035a5000001b9800000554000000000000000000000045a50000021180000046c000000000000000000000045a5000002588000002a0000000000000000000000045a500000076800000050000000100000000000000045a5000000768000000b0000000180000000000000045a5000000e98000000ac000000180000000000000045a50000007680000011c000000180000000000000045a5000000e9800000174000000200000000000000045a500000155800000114000000160000000000000045a500000076800000198000000160000000000000045a5000000e9800000260000000200000000000000045a50000015580000025c000000200000000000000045a5000001b9800000190000000180000000000000045a500000076800000220000000160000000000000035a5000000e98000003640000001e0000000000000045a5000001558000003d00000001e0000000000000045a5000001b98000003640000001e0000000000000045a500000211800000220000000180000000000000045a50000007680000029c000000100000000000000035a5000000e9800000468000000180000000000000045a500000155800000548000000180000000000000045a5000001b9800000554000000160000000000000045a50000021180000046c000000140000000000000045a5000002588000002a0000000100000000000000045a50000007680000030c000000000000000000000045a5000000e9800000550000000000000000000000045a5000001558000006b8000000000000000000000045a5000001b9800000730000000000000000000000045a5000002118000006c8000000000000000000000045a500000258800000558000000000000000000000045a50000028f800000310000000000000000000000035a500000076800000000000000000000000000000175a500000076800000050000000180000000000000045a5000000768000000b0000000280000000000000045a5000000e98000000ac000000280000000000000045a50000007680000011c000000300000000000000045a5000000e98000001740000003e0000000000000035a5000001558000001140000002e0000000000000045a5000000768000001980000002e0000000000000045a5000000e9800000260000000480000000000000045a50000015580000025c000000460000000000000045a5000001b98000001900000002e0000000000000035a5000000768000002200000002e0000000000000045a5000000e9800000364000000440000000000000045a5000001558000003d00000004e0000000000000045a5000001b9800000364000000460000000000000045a500000211800000220000000300000000000000035a50000007680000029c000000260000000000000045a5000000e98000004680000003e0000000000000045a500000155800000548000000440000000000000045a5000001b9800000554000000420000000000000045a50000021180000046c0000003c0000000000000035a5000002588000002a0000000280000000000000045a50000007680000030c000000180000000000000045a5000000e9800000550000000280000000000000045a5000001558000006b8000000300000000000000045a5000001b98000007300000002e0000000000000035a5000002118000006c80000002a0000000000000045a500000258800000558000000240000000000000045a50000028f800000310000000180000000000000045a50000007680000036c000000000000000000000045a5000000e980000061c000000000000000000000035a5000001558000007f8000000000000000000000045a5000001b98000008f8000000000000000000000045a500000211800000904000000000000000000000045a500000258800000810000000000000000000000045a50000028f800000628000000000000000000000045a5000002b6000000370000000000000000000000045a500000076800000050000000200000000000000045a5000000e98000000000000000000000000000001a5a5000000768000000b0000000380000000000000045a5000000e98000000ac000000380000000000000045a50000007680000011c000000480000000000000045a5000000e98000001740000005c0000000000000045a500000155800000114000000460000000000000045a5000000768000001980000004e0000000000000045a5000000e9800000260000000760000000000000035a50000015580000025c000000740000000000000045a5000001b98000001900000004e0000000000000045a5000000768000002200000004c0000000000000045a5000000e98000003640000007c0000000000000045a5000001558000003d00000008c0000000000000035a5000001b98000003640000007c0000000000000045a5000002118000002200000004e0000000000000045a50000007680000029c000000460000000000000045a5000000e9800000468000000740000000000000035a500000155800000548000000880000000000000045a5000001b98000005540000008a0000000000000045a50000021180000046c000000740000000000000045a5000002588000002a0000000480000000000000045a50000007680000030c000000360000000000000035a5000000e98000005500000005e0000000000000045a5000001558000006b8000000740000000000000045a5000001b9800000730000000760000000000000045a5000002118000006c80000006e0000000000000045a5000002588000005580000005c0000000000000045a50000028f800000310000000380000000000000045a50000007680000036c000000200000000000000045a5000000e980000061c000000380000000000000045a5000001558000007f8000000480000000000000045a5000001b98000008f80000004c0000000000000045a5000002118000009040000004a0000000000000045a500000258800000810000000420000000000000045a50000028f800000628000000340000000000000035a5000002b6000000370000000200000000000000045a5000000e98000006c8000000000000000000000045a500000155800000910000000000000000000000045a5000001b9800000a88000000000000000000000045a500000211800000b18000000000000000000000045a500000258800000a9c000000000000000000000045a50000028f800000930000000000000000000000035a5000002b60000006d0000000000000000000000045a5000000768000000b0000000480000000000000045a5000000e98000000ac000000460000000000000045a5000001558000000000000000000000000000001f5a50000007680000011c000000600000000000000035a5000000e98000001740000007c0000000000000045a5000001558000001140000005e0000000000000045a5000000768000001980000006e0000000000000045a5000000e9800000260000000a40000000000000035a50000015580000025c000000a20000000000000045a5000001b98000001900000006c0000000000000045a500000076800000220000000740000000000000045a5000000e9800000364000000ba0000000000000045a5000001558000003d0000000d20000000000000035a5000001b9800000364000000ba0000000000000045a500000211800000220000000760000000000000045a50000007680000029c0000006a0000000000000045a5000000e9800000468000000ba0000000000000045a500000155800000548000000de0000000000000035a5000001b9800000554000000e00000000000000045a50000021180000046c000000ba0000000000000045a5000002588000002a00000006e0000000000000045a50000007680000030c0000005e0000000000000045a5000000e9800000550000000a20000000000000035a5000001558000006b8000000d00000000000000045a5000001b9800000730000000da0000000000000045a5000002118000006c8000000ce0000000000000045a500000258800000558000000a40000000000000045a50000028f800000310000000600000000000000045a50000007680000036c000000460000000000000035a5000000e980000061c0000007c0000000000000045a5000001558000007f8000000a40000000000000045a5000001b98000008f8000000b40000000000000045a500000211800000904000000b20000000000000045a5000002588000008100000009e0000000000000045a50000028f8000006280000007c0000000000000035a5000002b6000000370000000480000000000000045a5000000e98000006c8000000480000000000000045a500000155800000910000000600000000000000045a5000001b9800000a880000006c0000000000000045a500000211800000b18000000700000000000000045a500000258800000a9c0000006a0000000000000045a50000028f8000009300000005a0000000000000035a5000002b60000006d0000000420000000000000045a5000001558000009f8000000000000000000000045a5000001b9800000be0000000000000000000000045a500000211800000ce8000000000000000000000045a500000258800000cf0000000000000000000000045a50000028f800000bf8000000000000000000000045a5000002b6000000a10000000000000000000000035a50000007680000011c000000780000000000000045a5000000e98000001740000009a0000000000000045a500000155800000114000000720000000000000045a5000001b9800000000000000000000000000000245a5000000768000001980000008e0000000000000035a5000000e9800000260000000d40000000000000045a50000015580000025c000000d20000000000000045a5000001b98000001900000008c0000000000000045a500000211800000000000000000000000000000205a5000000768000002200000009c0000000000000045a5000000e9800000364000000f80000000000000035a5000001558000003d0000001160000000000000045a5000001b9800000364000000f60000000000000045a5000002118000002200000009c0000000000000045a5000002588000000000000000000000000000001c5a50000007680000029c0000009a0000000000000045a5000000e9800000468000001080000000000000035a5000001558000005480000013c0000000000000045a5000001b98000005540000013e0000000000000045a50000021180000046c000001060000000000000045a5000002588000002a00000009e0000000000000045a50000028f800000000000000000000000000000185a500000000000000000000000000000000000000ed5a50000007680000030c0000008a0000000000000045a5000000e9800000550000000f60000000000000045a5000001558000006b80000013c0000000000000045a5000001b9800000730000001500000000000000045a5000002118000006c80000013c0000000000000045a500000258800000558000000f80000000000000045a50000028f8000003100000008e0000000000000035a5000002b6000000000000000000000000000000135a50000007680000036c000000760000000000000045a5000000e980000061c000000d00000000000000045a5000001558000007f8000001160000000000000045a5000001b98000008f8000001380000000000000045a500000211800000904000001360000000000000045a500000258800000810000001140000000000000035a50000028f800000628000000d40000000000000045a5000002b6000000370000000780000000000000045a5000000e98000006c80000009c0000000000000045a500000155800000910000000d20000000000000045a5000001b9800000a88000000f40000000000000045a500000211800000b18000000fe0000000000000045a500000258800000a9c000000f20000000000000035a50000028f800000930000000ce0000000000000045a5000002b60000006d00000009a0000000000000045a5000001558000009f8000000760000000000000045a5000001b9800000be00000008c0000000000000045a500000211800000ce8000000980000000000000045a500000258800000cf0000000980000000000000045a50000028f800000bf80000008a0000000000000035a5000002b6000000a10000000700000000000000045a5000001b9800000cf8000000000000000000000045a500000211800000e70000000000000000000000045a500000258800000ef0000000000000000000000045a50000028f800000e78000000000000000000000045a5000002b6000000d0000000000000000000000003
def indices2_15 : ℕ := 0x220220220220220220220220ba0ba0ba0ba0220220220220fa0fa0fa0fa0940940940940220220220f90f90f90f90f80f80f80f80670670670670220220220220f70f70f70f70f60f60f60f60f50f50f50350350350350220220220220220220220220ba0ba0ba0ba0220220220220fa0fa0fa0fa0940940940220220220220f90f90f90f90f80f80f80f80670670670670220220220220f70f70f70f70f60f60f60f50f50f50f50350350350350220220220220f40f40f40f40f30f30f30f30f20f20f20f20f10f10f10300300300300220220220220220220220220ba0ba0ba0ba0220220220220fa0fa0fa0940940940940220220220220f90f90f90f90f80f80f80f80670670670670220220220220f70f70f70f60f60f60f60f50f50f50f50350350350350220220220220f40f40f40f40f30f30f30f30f20f20f20f10f10f10f10300300300300220220220220f00f00f00f00ef0ef0ef0ef0ee0ee0ee0ee0ed0ed0ed0ec0ec0ec0ec02a02a02a02a0220220220220220220220220ba0ba0ba0ba0220220220220eb0eb0eb0940940940940220220220220ea0ea0ea0ea0e90e90e90e90670670670670220220220e80e80e80e80e70e70e70e70e60e60e60e60350350350350220220220220e50e50e50e50e40e40e40e30e30e30e30e20e20e20e20300300300300220220220220e10e10e10e10e00e00e00e00df0df0df0de0de0de0de0dd0dd0dd0dd02a02a02a02a0220220220220dc0dc0dc0dc0db0db0db0db0da0da0da0d90d90d90d90d80d80d80d80d70d70d70d70230230230230220220220220220220220220ba0ba0ba0220220220220d60d60d60d60940940940940220220220220d50d50d50d50d40d40d40d40670670670220220220220d30d30d30d30d20d20d20d20d10d10d10d10350350350350220220220d00d00d00d00cf0cf0cf0cf0ce0ce0ce0ce0cd0cd0cd0cd0300300300300220220220220cc0cc0cc0cb0cb0cb0cb0ca0ca0ca0ca0c90c90c90c90c80c80c80c802a02a02a02a0220220220220c70c70c70c60c60c60c60c50c50c50c50c40c40c40c40c30c30c30c30c20c20c20c20230230230230220220220c10c10c10c10c00c00c00c00bf0bf0bf0bf0be0be0be0be0bd0bd0bd0bd0bc0bc0bc0bc0bb0bb0bb01a01a01a01a0220220220220ba0ba0ba0ba0220220220220b90b90b90b90940940940220220220220b80b80b80b80b70b70b70b70670670670670220220220220b60b60b60b60b50b50b50b40b40b40b40350350350350220220220220b30b30b30b30b20b20b20b20b10b10b10b10b00b00b00300300300300220220220220af0af0af0af0ae0ae0ae0ae0ad0ad0ad0ad0ac0ac0ac0ac0ab0ab0ab02a02a02a02a0220220220220aa0aa0aa0aa0a90a90a90a90a80a80a80a80a70a70a70a70a60a60a60a50a50a50a50230230230230220220220220a40a40a40a40a30a30a30a30a20a20a20a20a10a10a10a00a00a00a009f09f09f09f09e09e09e09e01a01a01a01a09d09d09d09d09c09c09c09b09b09b09b09a09a09a09a09909909909909809809809809709709709709609609609602202202209509509509509409409409402202202202209309309309309209209209206706706706702202202209109109109109009009009008f08f08f08f03503503503502202202202208e08e08e08e08d08d08d08c08c08c08c08b08b08b08b03003003003002202202202208a08a08a08a08908908908908808808808708708708708608608608602a02a02a02a02202202202208508508508508408408408308308308308208208208208108108108108008008008002302302302302202202202207f07f07f07e07e07e07e07d07d07d07d07c07c07c07c07b07b07b07b07a07a07a07a07907907907901a01a01a07807807807807707707707707607607607607507507507507407407407407307307307307207207207107107107107007007007006f06f06f06f06e06e06e06e06d06d06d06d06c06c06c06c06b06b06b06a06a06a06a02202202202206906906906906806806806806706706706702202202202206606606606506506506506406406406403503503503502202202202206306306306306206206206106106106106006006006003003003003002202202202205f05f05f05f05e05e05e05e05d05d05d05c05c05c05c05b05b05b05b02a02a02a02a02202202202205a05a05a05a05905905905905805805805705705705705605605605605505505505502302302302302202202202205405405405405305305305205205205205105105105105005005005004f04f04f04f04e04e04e04e01a01a01a01a04d04d04d04c04c04c04c04b04b04b04b04a04a04a04a04904904904904804804804804704704704604604604604504504504504404404404404304304304304204204204204104104104104004004003f03f03f03f03e03e03e03e03d03d03d03d03c03c03c03c03b03b03b03b03a03a03a03a03903903902202202202203803803803803703703703703603603603603503503503502202202202203403403403303303303303203203203203103103103103003003003002202202202202f02f02f02f02e02e02e02d02d02d02d02c02c02c02c02b02b02b02b02a02a02a02a02202202202202902902902902802802802702702702702602602602602502502502502402402402402302302302302202202202102102102102002002002001f01f01f01f01e01e01e01e01d01d01d01d01c01c01c01c01b01b01b01a01a01a01a01901901901901801801801801701701701701601601601601501501501501401401401301301301301201201201201101101101101001001001000f00f00f00f00e00e00e00e00d00d00d00c00c00c00c00b00b00b00b00a00a00a00a009009009009008008008008007007007007006006006005005005005004004004004003003003003002002002002001001001001000000000
theorem valid2_15 : checkProfile 2 {0,1,2,3} 251 data2_15 indices2_15 = true := by
  decide +kernel

def data3_0 : ℕ := 0x7e9000003f483f481fa45eec0fd26ebe07e976a77e9
def indices3_0 : ℕ := 0x0
theorem valid3_0 : checkProfile 8 ∅ 1 data3_0 indices3_0 = true := by
  decide +kernel

def data3_1 : ℕ := 0x7e9000003f483f481fa45eec0fd26ebe076233ae0877e9000003f483f481fa45eec0fd26ebe06ae2ec20b47e9000003f483f481fa45eec0fd26ebe05c6286a0e87e9000003f483f481fa45eec0fd26ebe04b8210810e7e9000003f483f481fa45eec0fd26ebe039018f01287e9000003f483f481fa45eec0fd26ebe025c10841347e9000003f483f481fa45eec0fd26ebe012708111357e9000003f483f481fa45eec0fd26ebe00000000127
def indices3_1 : ℕ := 0x7007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem valid3_1 : checkProfile 8 {0} 8 data3_1 indices3_1 = true := by
  decide +kernel

def data3_2 : ℕ := 0x7e9000003f483f481fa45eec0ec62c52076355710867e9000003f483f481fa45eec0d5c281406ae53520b57e9000003f483f481fa45eec0b8a229e05c550970e97e9000003f483f481fa45eec096e1c4a04b74d6d10e7e9000003f483f481fa45eec07221566039149fb1267e9000003f483f481fa45eec04ba0e2e025d465f1347e9000003f483f481fa45eec025006f0012842c01357e9000003f483f481fa45eec0000000000003f48128
def indices3_2 : ℕ := 0x5005005005005005005004004004004004004004004004004004004004003003003003003003003003003003003003003003003003003003003002002002002002002002002002002002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006006006006006006006005005005005005005005005005005005005005004004004004004004004004004004004004004004004004004004004003003003003003003003003003003003003003003003003003003003003003003003003003003002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007007007007007007007006006006006006006006006006006006006006005005005005005005005005005005005005005005005005005005005004004004004004004004004004004004004004004004004004004004004004004004004004004003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007007007007007007007007007007007007007006006006006006006006006006006006006006006006006006006006005005005005005005005005005005005005005005005005005005005005005005005005005005004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007007007007007007007007007007007007007007007007007007007006006006006006006006006006006006006006006006006006006006006006006006006006006005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007007007007007007007007007007007007007007007007007007007007007007007007007006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000
theorem valid3_2 : checkProfile 8 {1} 8 data3_2 indices3_2 = true := by
  decide +kernel

def data3_3 : ℕ := 0x7e9000003f483f481fa45eec0b8a229e05450fcf0077e9000003f483f481fa45eec096e1c4a04440ccc00d7e9000003f483f481fa45eec07221566033109930137e9000003f483f481fa45eec04ba0e2e0217064501a7e9000003f483f481fa45eec025006f0010203060207e9000003f483f481fa45eec0d5c2814057a106e0077e9000003f483f481fa45eec0b8a229e04a50def00d7e9000003f483f481fa45eec096e1c4a03b70b250137e9000003f483f481fa45eec0722156602be083a01a7e9000003f483f481fa45eec04ba0e2e01c4054c0207e9000003f483f481fa45eec025006f000d5027f0267e9000003f483f481fa45eec0ec62c5205470fd50077e9000003f483f481fa45eec0d5c281404a60df200d7e9000003f483f481fa45eec0b8a229e03e40bac0137e9000003f483f481fa45eec096e1c4a0310093001a7e9000003f483f481fa45eec07221566023706a50207e9000003f483f481fa45eec04ba0e2e016304290267e9000003f483f481fa45eec025006f000a101e302d7e9000003f483f481fa45eec0ec62c5204460cd200d7e9000003f483f481fa45eec0d5c281403b80b280137e9000003f483f481fa45eec0b8a229e0310093001a7e9000003f483f481fa45eec096e1c4a025c07140207e9000003f483f481fa45eec0722156601a904fb0267e9000003f483f481fa45eec04ba0e2e0102030602d7e9000003f483f481fa45eec025006f00074015c0347e9000003f483f481fa45eec0ec62c52033109930137e9000003f483f481fa45eec0d5c281402bd083701a7e9000003f483f481fa45eec0b8a229e0235069f0207e9000003f483f481fa45eec096e1c4a01a804f80277e9000003f483f481fa45eec072215660122036602d7e9000003f483f481fa45eec04ba0e2e00ae020a0337e9000003f483f481fa45eec025006f0004d00e702d7e9000003f483f481fa45eec0ec62c52021606420197e9000003f483f481fa45eec0d5c281401c205460207e9000003f483f481fa45eec0b8a229e016104230277e9000003f483f481fa45eec096e1c4a0101030302d7e9000003f483f481fa45eec0722156600ae020a0337e9000003f483f481fa45eec04ba0e2e0067013502d7e9000003f483f481fa45eec025006f0002d00870277e9000003f483f481fa45eec0ec62c52010103030207e9000003f483f481fa45eec0d5c281400d4027c0277e9000003f483f481fa45eec0b8a229e00a001e002d7e9000003f483f481fa45eec096e1c4a007301590337e9000003f483f481fa45eec07221566004d00e702d7e9000003f483f481fa45eec04ba0e2e002d00870277e9000003f483f481fa45eec025006f0001300390207e9000003f483f481fa45eec0ec62c52000000000267e9000003f483f481fa45eec0d5c28140000000002d7e9000003f483f481fa45eec0b8a229e000000000347e9000003f483f481fa45eec096e1c4a0000000002d7e9000003f483f481fa45eec07221566000000000267e9000003f483f481fa45eec04ba0e2e000000000207e9000003f483f481fa45eec025006f00000000001a7e9000003f483f481fa45eec0000000000000000128
def indices3_3 : ℕ := 0x3503503503503503503503403403403403403403403403403403403403403303303303303303303303303303303303303303303303303303303303203203203203203203203203203203203203203203203203203203203203203203203203203203103103103103103103103103103103103103103103103103103103103103103103103103103103103103103103103100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003003003003003003003002f02f02f02f02f02f02f02f02f02f02f02f02f02e02e02e02e02e02e02e02e02e02e02e02e02e02e02e02e02e02e02e02d02d02d02d02d02d02d02d02d02d02d02d02d02d02d02d02d02d02d02d02d02d02d02d02d02d02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02c02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b02b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a02a02a02a02a02a02a02902902902902902902902902902902902902902802802802802802802802802802802802802802802802802802802802702702702702702702702702702702702702702702702702702702702702702702702702702702602602602602602602602602602602602602602602602602602602602602602602602602602602602602602602602602502502502502502502502502502502502502502502502502502502502502502502502502502502502502502502502502502502502502502502402402402402402402402402402402402402402402402402402402402402402402402402402402402402402402402402402402402402402402402402402402402402400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002302302302302302302302302302302302302302202202202202202202202202202202202202202202202202202202202102102102102102102102102102102102102102102102102102102102102102102102102102102002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002001f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01f01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01e01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d01d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01c01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01b01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01a01901901901901901901901901901901901901901901901901901901901901901901901901901901901901901901901901901901901901901901901801801801801801801801801801801801801801801801801801801801801801801801801801801801801801801801801801801801801801801801801801801801801801701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701701601601601601601601601601601601601601601601601601601601601601601601601601601601601601601601601601601601601601601601601601601601601601600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001501501501501501501501501501501501501501501501501501501501501501501501501501401401401401401401401401401401401401401401401401401401401401401401401401401401401401401401401401301301301301301301301301301301301301301301301301301301301301301301301301301301301301301301301301301301301301301301301201201201201201201201201201201201201201201201201201201201201201201201201201201201201201201201201201201201201201201201201201201201201201101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101101001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001000f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00d00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a009009009009009009009009009009009009009009009009009009009009009009009009009009009009009009009009009009009009009009009008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008008000000000000000000000000000000000000000000000000000000000000000000000000000000007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007007006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006006005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005005004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004004003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003003002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002002001001001001001001001001001001001001001001001001001001001001001001001001001001000000000000000000000000000000000000000000000000000000000
theorem valid3_3 : checkProfile 8 {0,1} 54 data3_3 indices3_3 = true := by
  decide +kernel

def data3_4 : ℕ := 0x7e9000003f483f480000000000003f4800005eec12b7e9000003f483f4804ac04ac0256419e012b60171307e9000003f483f48096c096c04b643fe025b61471347e9000003f483f480e3c0e3c071e4666038f627b1257e9000003f483f4812d012d0096848b004b463a01117e9000003f483f481d841d840ec24e0a0761664d0887e9000003f483f481aac1aac0d564c9e06ab65970b67e9000003f483f48171417140b8a4ad205c564b10e6
def indices3_4 : ℕ := 0x7007007007007007007006006006006006006007007007007007007007005005005005005005006006006006006006006007007007007007007004004004004004004005005005005005005005006006006006006006007007007007007007007003003003003003003004004004004004004004005005005005005005006006006006006006007007007007007007007000000000000000000003003003003003003003004004004004004004005005005005005005005006006006006006006007007007007007007007007007007007007007006006006006006006007007007007007007007005005005005005005006006006006006006006007007007007007007004004004004004004005005005005005005005006006006006006006007007007007007007007003003003003003003004004004004004004004005005005005005005006006006006006006007007007007007007007000000000000000000003003003003003003003004004004004004004005005005005005005005006006006006006006007007007007007007001001001001001001001000000000000000000003003003003003003003004004004004004004005005005005005005005006006006006006006007007007007007007007007007007007007007006006006006006006007007007007007007007005005005005005005006006006006006006006007007007007007007004004004004004004005005005005005005005006006006006006006007007007007007007007003003003003003003004004004004004004004005005005005005005006006006006006006007007007007007007007000000000000000000003003003003003003003004004004004004004005005005005005005005006006006006006006007007007007007007001001001001001001001000000000000000000003003003003003003003004004004004004004005005005005005005005006006006006006006007007007007007007002002002002002002002001001001001001001000000000000000000000003003003003003003004004004004004004004005005005005005005006006006006006006007007007007007007007006006006006006006007007007007007007007005005005005005005006006006006006006006007007007007007007004004004004004004005005005005005005005006006006006006006007007007007007007007003003003003003003004004004004004004004005005005005005005006006006006006006007007007007007007007000000000000000000003003003003003003003004004004004004004005005005005005005005006006006006006006007007007007007007001001001001001001001000000000000000000003003003003003003003004004004004004004005005005005005005005006006006006006006007007007007007007002002002002002002002001001001001001001000000000000000000000003003003003003003004004004004004004004005005005005005005006006006006006006007007007007007007007002002002002002002001001001001001001001000000000000000000003003003003003003003004004004004004004005005005005005005006006006006006006006005005005005005005006006006006006006006007007007007007007004004004004004004004005005005005005005006006006006006006007007007007007007007003003003003003003004004004004004004004005005005005005005006006006006006006006007007007007007007000000000000000000003003003003003003003004004004004004004005005005005005005005006006006006006006007007007007007007007001001001001001001000000000000000000003003003003003003003004004004004004004005005005005005005005006006006006006006007007007007007007007002002002002002002001001001001001001000000000000000000000003003003003003003004004004004004004004005005005005005005006006006006006006006007007007007007007002002002002002002001001001001001001001000000000000000000003003003003003003003004004004004004004005005005005005005005006006006006006006002002002002002002001001001001001001001000000000000000000003003003003003003003004004004004004004005005005005005005005004004004004004004005005005005005005006006006006006006006007007007007007007003003003003003003003004004004004004004005005005005005005005006006006006006006007007007007007007000000000000000000000003003003003003003004004004004004004004005005005005005005006006006006006006006007007007007007007001001001001001001000000000000000000000003003003003003003004004004004004004004005005005005005005006006006006006006006007007007007007007002002002002002002001001001001001001001000000000000000000003003003003003003003004004004004004004005005005005005005005006006006006006006007007007007007007002002002002002002002001001001001001001000000000000000000000003003003003003003004004004004004004004005005005005005005006006006006006006002002002002002002002001001001001001001000000000000000000000003003003003003003004004004004004004004005005005005005005002002002002002002001001001001001001001000000000000000000003003003003003003003004004004004004004003003003003003003003004004004004004004005005005005005005006006006006006006006007007007007007007000000000000000000000003003003003003003004004004004004004004005005005005005005006006006006006006007007007007007007007001001001001001001000000000000000000000003003003003003003004004004004004004004005005005005005005006006006006006006007007007007007007007002002002002002002001001001001001001001000000000000000000003003003003003003003004004004004004004005005005005005005006006006006006006006007007007007007007002002002002002002002001001001001001001000000000000000000000003003003003003003004004004004004004005005005005005005005006006006006006006002002002002002002002001001001001001001000000000000000000000003003003003003003004004004004004004005005005005005005005002002002002002002001001001001001001001000000000000000000003003003003003003003004004004004004004002002002002002002001001001001001001001000000000000000000003003003003003003003000000000000000000003003003003003003003004004004004004004005005005005005005006006006006006006006007007007007007007001001001001001001001000000000000000000003003003003003003003004004004004004004005005005005005005006006006006006006006007007007007007007002002002002002002002001001001001001001000000000000000000000003003003003003003004004004004004004005005005005005005005006006006006006006007007007007007007007002002002002002002001001001001001001001000000000000000000003003003003003003004004004004004004004005005005005005005006006006006006006006002002002002002002001001001001001001001000000000000000000003003003003003003004004004004004004004005005005005005005002002002002002002002001001001001001001000000000000000000000003003003003003003004004004004004004002002002002002002002001001001001001001000000000000000000000003003003003003003002002002002002002002001001001001001001000000000000000000
theorem valid3_4 : checkProfile 8 {2} 8 data3_4 indices3_4 = true := by
  decide +kernel

def data3_5 : ℕ := 0x7e9000003f483f48171417140b8a4ad2054422cc0067e9000003f483f4812d012d0096848b0044021c800d7e9000003f483f480e3c0e3c071e4666032e20b60137e9000003f483f48096c096c04b643fe02141f9c01a7e9000003f483f4804ac04ac0256419e01031e8b01f7e9000003f483f480000000000003f4800001d880287e9000003f483f481aac1aac0d564c9e0577202f0077e9000003f483f48171417140b8a4ad204a31f5b00c7e9000003f483f4812d012d0096848b003b31e6b0147e9000003f483f480e3c0e3c071e466602ba1d720197e9000003f483f48096c096c04b643fe01c11c790217e9000003f483f4804ac04ac0256419e00d51b8d0257e9000003f483f480000000000003f4800001ab802e7e9000003f483f481d841d840ec24e0a05451c5d0077e9000003f483f481aac1aac0d564c9e04a31bbb00d7e9000003f483f48171417140b8a4ad203e21afa0137e9000003f483f4812d012d0096848b0030c1a2401a7e9000003f483f480e3c0e3c071e46660233194b0207e9000003f483f48096c096c04b643fe016118790277e9000003f483f4804ac04ac0256419e00a017b802b7e9000003f483f480000000000003f48000017180357e9000003f483f480000000000003f48000012e002e7e9000003f483f481d841d840ec24e0a0444172400d7e9000003f483f481aac1aac0d564c9e03b616960147e9000003f483f48171417140b8a4ad2030e15ee0197e9000003f483f4812d012d0096848b0025915390217e9000003f483f480e3c0e3c071e466601a614860267e9000003f483f48096c096c04b643fe010113e102d7e9000003f483f4804ac04ac0256419e007213520327e9000003f483f480000000000003f4800000e400277e9000003f483f4804ac04ac0256419e004b0e8b02d7e9000003f483f481d841d840ec24e0a032e116e0127e9000003f483f481aac1aac0d564c9e02ba10fa01a7e9000003f483f48171417140b8a4ad20231107101f7e9000003f483f4812d012d0096848b001a40fe40287e9000003f483f480e3c0e3c071e4666011e0f5e02d7e9000003f483f48096c096c04b643fe00ad0eed0347e9000003f483f480000000000003f480000097001e7e9000003f483f4804ac04ac0256419e002d099d0277e9000003f483f48096c096c04b643fe006809d802c7e9000003f483f481d841d840ec24e0a02140b8401a7e9000003f483f481aac1aac0d564c9e01c00b300207e9000003f483f48171417140b8a4ad2015f0acf0287e9000003f483f4812d012d0096848b000ff0a6f02d7e9000003f483f480e3c0e3c071e466600ad0a1d0347e9000003f483f480000000000003f480000049c01a7e9000003f483f4804ac04ac0256419e001304af0207e9000003f483f48096c096c04b643fe002e04ca0267e9000003f483f480e3c0e3c071e4666004d04e902c7e9000003f483f481d841d840ec24e0a00ff059b0207e9000003f483f481aac1aac0d564c9e00d2056e0277e9000003f483f48171417140b8a4ad2009f053b02e7e9000003f483f4812d012d0096848b00073050f0347e9000003f483f480000000000003f48000000000137e9000003f483f4804ac04ac0256419e0000000001b7e9000003f483f48096c096c04b643fe0000000001f7e9000003f483f480e3c0e3c071e4666000000000267e9000003f483f4812d012d0096848b00000000002c7e9000003f483f481d841d840ec24e0a000000000287e9000003f483f481aac1aac0d564c9e0000000002d7e9000003f483f48171417140b8a4ad200000000033
def indices3_5 : ℕ := 0x3703703703703703703703803803803803803803703703703703703703703903903903903903903803803803803803803803703703703703703703a03a03a03a03a03a03903903903903903903903803803803803803803703703703703703703703b03b03b03b03b03b03a03a03a03a03a03a03a03903903903903903903803803803803803803703703703703703703703c03c03c03c03c03c03b03b03b03b03b03b03b03a03a03a03a03a03a03903903903903903903903803803803803803803703703703703703703003003003003003003003103103103103103103003003003003003003003203203203203203203103103103103103103103003003003003003003303303303303303303203203203203203203203103103103103103103003003003003003003003403403403403403403303303303303303303303203203203203203203103103103103103103003003003003003003003503503503503503503403403403403403403403303303303303303303203203203203203203203103103103103103103003003003003003003603603603603603603603503503503503503503403403403403403403403303303303303303303203203203203203203203103103103103103103003003003003003002802802802802802802802902902902902902902802802802802802802802a02a02a02a02a02a02902902902902902902902802802802802802802b02b02b02b02b02b02a02a02a02a02a02a02a02902902902902902902802802802802802802802c02c02c02c02c02c02b02b02b02b02b02b02b02a02a02a02a02a02a02902902902902902902802802802802802802802d02d02d02d02d02d02c02c02c02c02c02c02c02b02b02b02b02b02b02a02a02a02a02a02a02a02902902902902902902802802802802802802e02e02e02e02e02e02e02d02d02d02d02d02d02c02c02c02c02c02c02c02b02b02b02b02b02b02a02a02a02a02a02a02a02902902902902902902802802802802802802f02f02f02f02f02f02f02e02e02e02e02e02e02d02d02d02d02d02d02d02c02c02c02c02c02c02b02b02b02b02b02b02b02a02a02a02a02a02a02902902902902902902802802802802802802802002002002002002002702702702702702702702102102102102102102002002002002002002002702702702702702702202202202202202202102102102102102102102002002002002002002702702702702702702702302302302302302302202202202202202202202102102102102102102002002002002002002702702702702702702702402402402402402402302302302302302302302202202202202202202102102102102102102102002002002002002002702702702702702702502502502502502502502402402402402402402302302302302302302302202202202202202202102102102102102102102002002002002002002702702702702702702602602602602602602602502502502502502502402402402402402402402302302302302302302202202202202202202202102102102102102102002002002002002002702702702702702702702602602602602602602502502502502502502502402402402402402402302302302302302302302202202202202202202102102102102102102002002002002002002001801801801801801801e01e01e01e01e01e01e01f01f01f01f01f01f01901901901901901901901801801801801801801e01e01e01e01e01e01f01f01f01f01f01f01f01a01a01a01a01a01a01901901901901901901901801801801801801801e01e01e01e01e01e01e01f01f01f01f01f01f01b01b01b01b01b01b01a01a01a01a01a01a01a01901901901901901901801801801801801801801e01e01e01e01e01e01f01f01f01f01f01f01f01c01c01c01c01c01c01b01b01b01b01b01b01a01a01a01a01a01a01a01901901901901901901801801801801801801801e01e01e01e01e01e01f01f01f01f01f01f01f01d01d01d01d01d01d01c01c01c01c01c01c01b01b01b01b01b01b01b01a01a01a01a01a01a01901901901901901901901801801801801801801e01e01e01e01e01e01e01f01f01f01f01f01f01d01d01d01d01d01d01c01c01c01c01c01c01c01b01b01b01b01b01b01a01a01a01a01a01a01a01901901901901901901801801801801801801801e01e01e01e01e01e01d01d01d01d01d01d01c01c01c01c01c01c01c01b01b01b01b01b01b01a01a01a01a01a01a01a01901901901901901901801801801801801801801001001001001001001501501501501501501601601601601601601601701701701701701701101101101101101101101001001001001001001501501501501501501501601601601601601601701701701701701701201201201201201201201101101101101101101001001001001001001001501501501501501501601601601601601601601701701701701701701301301301301301301201201201201201201201101101101101101101001001001001001001001501501501501501501601601601601601601601701701701701701701401401401401401401301301301301301301301201201201201201201101101101101101101101001001001001001001501501501501501501501601601601601601601701701701701701701401401401401401401401301301301301301301201201201201201201201101101101101101101001001001001001001001501501501501501501601601601601601601401401401401401401401301301301301301301201201201201201201201101101101101101101001001001001001001001501501501501501501401401401401401401301301301301301301301201201201201201201101101101101101101101001001001001001000800800800800800800800c00c00c00c00c00c00d00d00d00d00d00d00e00e00e00e00e00e00e00f00f00f00f00f00f00900900900900900900900800800800800800800c00c00c00c00c00c00c00d00d00d00d00d00d00e00e00e00e00e00e00f00f00f00f00f00f00f00a00a00a00a00a00a00900900900900900900900800800800800800800c00c00c00c00c00c00c00d00d00d00d00d00d00e00e00e00e00e00e00f00f00f00f00f00f00f00b00b00b00b00b00b00a00a00a00a00a00a00a00900900900900900900800800800800800800800c00c00c00c00c00c00d00d00d00d00d00d00e00e00e00e00e00e00e00f00f00f00f00f00f00b00b00b00b00b00b00b00a00a00a00a00a00a00900900900900900900900800800800800800800c00c00c00c00c00c00d00d00d00d00d00d00d00e00e00e00e00e00e00b00b00b00b00b00b00b00a00a00a00a00a00a00900900900900900900900800800800800800800c00c00c00c00c00c00d00d00d00d00d00d00d00b00b00b00b00b00b00a00a00a00a00a00a00a00900900900900900900800800800800800800800c00c00c00c00c00c00b00b00b00b00b00b00a00a00a00a00a00a00a009009009009009009008008008008008008008000000000000000000003003003003003003003004004004004004004005005005005005005006006006006006006006007007007007007007001001001001001001001000000000000000000003003003003003003003004004004004004004005005005005005005006006006006006006006007007007007007007002002002002002002002001001001001001001000000000000000000000003003003003003003004004004004004004005005005005005005005006006006006006006007007007007007007007002002002002002002001001001001001001001000000000000000000003003003003003003004004004004004004004005005005005005005006006006006006006006002002002002002002001001001001001001001000000000000000000003003003003003003004004004004004004004005005005005005005002002002002002002002001001001001001001000000000000000000000003003003003003003004004004004004004002002002002002002002001001001001001001000000000000000000000003003003003003003002002002002002002002001001001001001001000000000000000000
theorem valid3_5 : checkProfile 8 {0,2} 61 data3_5 indices3_5 = true := by
  decide +kernel

def data3_6 : ℕ := 0x7e9000003f483f4804ac04ac0000000000003f480197e9000003f483f4804ac04ac0026002600133f5b01e7e9000003f483f48096c096c0000000000003f480217e9000003f483f4804ac04ac005a005a002d3f750257e9000003f483f48096c096c00580058002c3f740277e9000003f483f480e3c0e3c0000000000003f480257e9000003f483f4804ac04ac009a009a004d3f9502b7e9000003f483f48096c096c00c800c800643fac02e7e9000003f483f480e3c0e3c009a009a004d3f9502d7e9000003f483f4812d012d00000000000003f480307e9000003f483f48171417140a8a0a8a0545448d0067e9000003f483f4812d012d0088408840442438a00e7e9000003f483f480e3c0e3c065e065e032f42770127e9000003f483f48096c096c042604260213415b0187e9000003f483f4804ac04ac020a020a0105404d0227e9000003f483f481aac1aac0aee0aee057744bf0077e9000003f483f48171417140948094804a443ec00d7e9000003f483f4812d012d0076a076a03b542fd0147e9000003f483f480e3c0e3c0578057802bc420401a7e9000003f483f48096c096c037e037e01bf410701f7e9000003f483f4804ac04ac01ae01ae00d7401f0267e9000003f483f481d841d840a880a880544448c0077e9000003f483f481aac1aac0942094204a143e900c7e9000003f483f481714171407c607c603e3432b0157e9000003f483f4812d012d006180618030c42540187e9000003f483f480e3c0e3c046804680234417c0217e9000003f483f48096c096c02ba02ba015d40a50267e9000003f483f4804ac04ac0144014400a23fea02d7e9000003f483f48000000000000000000003f4812b7e9000003f483f481d841d84088408840442438a00c7e9000003f483f481aac1aac0766076603b342fb0147e9000003f483f4817141714061c061c030e42560197e9000003f483f4812d012d004ae04ae0257419f0207e9000003f483f480e3c0e3c034c034c01a640ee0277e9000003f483f48096c096c01f601f600fb404302c7e9000003f483f4804ac04ac00e800e800743fbc0347e9000003f483f481d841d84065e065e032f42770137e9000003f483f481aac1aac0574057402ba420201a7e9000003f483f4817141714046804680234417c01f7e9000003f483f4812d012d00348034801a440ec0277e9000003f483f480e3c0e3c023e023e011f406702c7e9000003f483f48096c096c0152015200a93ff10357e9000003f483f481d841d84042c042c0216415e01b7e9000003f483f481aac1aac0380038001c0410801f7e9000003f483f481714171402c402c4016240aa0287e9000003f483f4812d012d001fc01fc00fe404602c7e9000003f483f480e3c0e3c0158015800ac3ff40337e9000003f483f481d841d84020402040102404a0217e9000003f483f481aac1aac01a601a600d3401b0277e9000003f483f48171417140144014400a23fea02d7e9000003f483f4812d012d000e400e400723fba0347e9000003f483f481d841d840000000000003f480267e9000003f483f481aac1aac0000000000003f4802f7e9000003f483f48171417140000000000003f48031
def indices3_6 : ℕ := 0x1901901901901901901901201201201201201201901901901901901901900c00c00c00c00c00c02f02f02f02f02f02f02f01901901901901901900700700700700700702e02e02e02e02e02e02e03203203203203203201901901901901901901900300300300300300302d02d02d02d02d02d02d03103103103103103103403403403403403401901901901901901901900000000000000000002c02c02c02c02c02c02c03003003003003003003303303303303303303303503503503503503501901901901901901901901901901901901901901a01a01a01a01a01a01901901901901901901901301301301301301301201201201201201201201901901901901901900d00d00d00d00d00d00c00c00c00c00c00c00c02f02f02f02f02f02f01901901901901901901900800800800800800800700700700700700700702e02e02e02e02e02e03203203203203203201901901901901901901900400400400400400400300300300300300300302d02d02d02d02d02d03103103103103103103103403403403403403401901901901901901900100100100100100100100000000000000000002c02c02c02c02c02c02c03003003003003003003303303303303303303303503503503503503501901901901901901901901901901901901901902102102102102102101901901901901901901901b01b01b01b01b01b01a01a01a01a01a01a01a01901901901901901901401401401401401401301301301301301301301201201201201201201901901901901901901900e00e00e00e00e00e00d00d00d00d00d00d00d00c00c00c00c00c00c02f02f02f02f02f02f01901901901901901901900900900900900900900800800800800800800800700700700700700702e02e02e02e02e02e02e03203203203203203201901901901901901900500500500500500500500400400400400400400300300300300300300302d02d02d02d02d02d03103103103103103103103403403403403403401901901901901901900200200200200200200200100100100100100100000000000000000000002c02c02c02c02c02c03003003003003003003003303303303303303303503503503503503501901901901901901901902702702702702702701901901901901901901902202202202202202202102102102102102102101901901901901901901c01c01c01c01c01c01b01b01b01b01b01b01b01a01a01a01a01a01a01901901901901901901901501501501501501501401401401401401401401301301301301301301201201201201201201901901901901901901900f00f00f00f00f00f00e00e00e00e00e00e00e00d00d00d00d00d00d00c00c00c00c00c00c00c02f02f02f02f02f02f01901901901901901900a00a00a00a00a00a00a00900900900900900900800800800800800800800700700700700700702e02e02e02e02e02e02e03203203203203203201901901901901901900600600600600600600600500500500500500500400400400400400400400300300300300300302d02d02d02d02d02d02d03103103103103103103403403403403403401901901901901901901900200200200200200200100100100100100100100000000000000000002c02c02c02c02c02c02c03003003003003003003303303303303303303503503503503503503502802802802802802802702702702702702702701901901901901901902302302302302302302302202202202202202202102102102102102101901901901901901901901d01d01d01d01d01d01c01c01c01c01c01c01c01b01b01b01b01b01b01a01a01a01a01a01a01a01901901901901901901601601601601601601501501501501501501501401401401401401401301301301301301301301201201201201201201901901901901901901901001001001001001000f00f00f00f00f00f00e00e00e00e00e00e00e00d00d00d00d00d00d00c00c00c00c00c00c00c02f02f02f02f02f02f01901901901901901901900b00b00b00b00b00b00a00a00a00a00a00a00900900900900900900900800800800800800800700700700700700700702e02e02e02e02e02e03203203203203203203201901901901901901900600600600600600600500500500500500500500400400400400400400300300300300300300302d02d02d02d02d02d03103103103103103103103403403403403403400200200200200200200100100100100100100100000000000000000002c02c02c02c02c02c02c03003003003003003003303303303303303303302902902902902902902802802802802802802702702702702702702701901901901901901902402402402402402402402302302302302302302202202202202202202202102102102102102101901901901901901901e01e01e01e01e01e01e01d01d01d01d01d01d01c01c01c01c01c01c01c01b01b01b01b01b01b01a01a01a01a01a01a01a01901901901901901901701701701701701701601601601601601601601501501501501501501401401401401401401401301301301301301301201201201201201201201901901901901901901101101101101101101001001001001001001000f00f00f00f00f00f00e00e00e00e00e00e00e00d00d00d00d00d00d00c00c00c00c00c00c00c02f02f02f02f02f02f01901901901901901900b00b00b00b00b00b00b00a00a00a00a00a00a00900900900900900900900800800800800800800700700700700700700702e02e02e02e02e02e03203203203203203200600600600600600600600500500500500500500400400400400400400400300300300300300302d02d02d02d02d02d02d03103103103103103100200200200200200200100100100100100100100000000000000000002c02c02c02c02c02c02c03003003003003003002a02a02a02a02a02a02a02902902902902902902802802802802802802702702702702702702701901901901901901902502502502502502502502402402402402402402302302302302302302302202202202202202202102102102102102101901901901901901901901f01f01f01f01f01f01e01e01e01e01e01e01e01d01d01d01d01d01d01c01c01c01c01c01c01c01b01b01b01b01b01b01a01a01a01a01a01a01901901901901901901901801801801801801801701701701701701701701601601601601601601501501501501501501501401401401401401401301301301301301301201201201201201201201901901901901901901101101101101101101101001001001001001000f00f00f00f00f00f00f00e00e00e00e00e00e00d00d00d00d00d00d00c00c00c00c00c00c00c02f02f02f02f02f02f00b00b00b00b00b00b00b00a00a00a00a00a00a00900900900900900900900800800800800800800700700700700700702e02e02e02e02e02e02e00600600600600600600500500500500500500500400400400400400400300300300300300300302d02d02d02d02d02d00200200200200200200100100100100100100100000000000000000002c02c02c02c02c02c02c02b02b02b02b02b02b02a02a02a02a02a02a02a02902902902902902902802802802802802802702702702702702702701901901901901901902602602602602602602602502502502502502502402402402402402402402302302302302302302202202202202202202102102102102102102101901901901901901902002002002002002002001f01f01f01f01f01f01e01e01e01e01e01e01e01d01d01d01d01d01d01c01c01c01c01c01c01b01b01b01b01b01b01b01a01a01a01a01a01a01901901901901901901901801801801801801801701701701701701701701601601601601601601501501501501501501401401401401401401401301301301301301301201201201201201201201101101101101101101001001001001001001000f00f00f00f00f00f00e00e00e00e00e00e00d00d00d00d00d00d00d00c00c00c00c00c00c00b00b00b00b00b00b00b00a00a00a00a00a00a009009009009009009009008008008008008008007007007007007007006006006006006006006005005005005005005004004004004004004004003003003003003003002002002002002002002001001001001001001000000000000000000
theorem valid3_6 : checkProfile 8 {1,2} 54 data3_6 indices3_6 = true := by
  decide +kernel

def data3_7 : ℕ := 0x7e9000003f483f4804ac04ac00e800e8005a005a0067e9000003f483f48096c096c01520152008300830067e9000003f483f4804ac04ac009a009a003900390077e9000003f483f480e3c0e3c01580158008600860067e9000003f483f48096c096c00c800c8004b004b0077e9000003f483f4804ac04ac005a005a002000200067e9000003f483f4812d012d000e400e4005900590067e9000003f483f480e3c0e3c009a009a003a003a0077e9000003f483f48096c096c00580058002000200067e9000003f483f4804ac04ac00260026000d000d0067e9000003f483f4804ac04ac01440144006100610067e9000003f483f48096c096c01f601f6009600960067e9000003f483f4804ac04ac00e800e8004000400077e9000003f483f480e3c0e3c023e023e00ac00ac0067e9000003f483f48096c096c01520152005e005e0077e9000003f483f4804ac04ac009a009a002600260067e9000003f483f4812d012d001fc01fc009900990067e9000003f483f480e3c0e3c01580158006000600077e9000003f483f48096c096c00c800c8003300330067e9000003f483f4804ac04ac005a005a001400140067e9000003f483f481714171401440144006200620067e9000003f483f4812d012d000e400e4004000400077e9000003f483f480e3c0e3c009a009a002700270067e9000003f483f48096c096c00580058001400140077e9000003f483f4804ac04ac00260026000700070067e9000003f483f4804ac04ac01ae01ae006100610067e9000003f483f48096c096c02ba02ba009f009f0067e9000003f483f4804ac04ac01440144004000400077e9000003f483f480e3c0e3c034c034c00c000c00067e9000003f483f48096c096c01f601f6006400640077e9000003f483f4804ac04ac00e800e8002600260067e9000003f483f4812d012d00348034800bf00bf0067e9000003f483f480e3c0e3c023e023e007300730077e9000003f483f48096c096c01520152003900390067e9000003f483f4804ac04ac009a009a001300130067e9000003f483f481714171402c402c400a200a20067e9000003f483f4812d012d001fc01fc006600660077e9000003f483f480e3c0e3c01580158003a003a0067e9000003f483f48096c096c00c800c8001a001a0077e9000003f483f4804ac04ac005a005a000700070067e9000003f483f481aac1aac01a601a6006000600077e9000003f483f481714171401440144004200420067e9000003f483f4812d012d000e400e4002600260077e9000003f483f480e3c0e3c009a009a001400140067e9000003f483f48096c096c00580058000700070077e9000003f483f4804ac04ac020a020a005a005a0067e9000003f483f48096c096c037e037e009a009a0067e9000003f483f4804ac04ac01ae01ae004000400077e9000003f483f480e3c0e3c0468046800c100c10067e9000003f483f48096c096c02ba02ba006600660077e9000003f483f4804ac04ac01440144002600260067e9000003f483f4812d012d004ae04ae00cc00cc0067e9000003f483f480e3c0e3c034c034c007a007a0077e9000003f483f48096c096c01f601f6003800380067e9000003f483f4804ac04ac00e800e8001300130067e9000003f483f48171417140468046800c000c00067e9000003f483f4812d012d003480348007900790077e9000003f483f480e3c0e3c023e023e004000400067e9000003f483f48096c096c01520152001900190077e9000003f483f4804ac04ac009a009a000600060067e9000003f483f481aac1aac03800380009a009a0077e9000003f483f481714171402c402c4006800680067e9000003f483f4812d012d001fc01fc003900390077e9000003f483f480e3c0e3c01580158001a001a0067e9000003f483f48096c096c00c800c8000600060077e9000003f483f481d841d8402040204005b005b0077e9000003f483f481aac1aac01a601a6004000400067e9000003f483f481714171401440144002800280077e9000003f483f4812d012d000e400e4001300130067e9000003f483f480e3c0e3c009a009a000700070077e9000003f483f4804ac04ac00000000000000000197e9000003f483f48096c096c04260426008600860067e9000003f483f4804ac04ac020a020a003900390077e9000003f483f480e3c0e3c0578057800ac00ac0077e9000003f483f48096c096c037e037e006000600067e9000003f483f4804ac04ac01ae01ae002600260067e9000003f483f4812d012d00618061800bf00bf0067e9000003f483f480e3c0e3c04680468007200720077e9000003f483f48096c096c02ba02ba003900390067e9000003f483f4804ac04ac01440144001200120077e9000003f483f4817141714061c061c00be00be0067e9000003f483f4812d012d004ae04ae007800780077e9000003f483f480e3c0e3c034c034c003f003f0067e9000003f483f48096c096c01f601f6001800180077e9000003f483f4804ac04ac00e800e8000600060067e9000003f483f481aac1aac0574057400ad00ad0067e9000003f483f481714171404680468007200720067e9000003f483f4812d012d003480348003f003f0077e9000003f483f480e3c0e3c023e023e001900190067e9000003f483f48096c096c01520152000600060077e9000003f483f481d841d84042c042c008700870067e9000003f483f481aac1aac03800380006000600067e9000003f483f481714171402c402c4003a003a0077e9000003f483f4812d012d001fc01fc001900190067e9000003f483f480e3c0e3c01580158000600060077e9000003f483f481d841d8402040204003a003a0067e9000003f483f481aac1aac01a601a6002600260077e9000003f483f481714171401440144001400140067e9000003f483f4812d012d000e400e4000600060077e9000003f483f4804ac04ac00260026000000000127e9000003f483f48096c096c00000000000000000217e9000003f483f480e3c0e3c065e065e008700870067e9000003f483f48096c096c04260426004e004e0067e9000003f483f4804ac04ac020a020a002100210077e9000003f483f4812d012d0076a076a009a009a0077e9000003f483f480e3c0e3c05780578006100610067e9000003f483f48096c096c037e037e003400340077e9000003f483f4804ac04ac01ae01ae001400140067e9000003f483f481714171407c607c6009f009f0077e9000003f483f4812d012d006180618006600660067e9000003f483f480e3c0e3c04680468003a003a0077e9000003f483f48096c096c02ba02ba001a001a0067e9000003f483f4804ac04ac01440144000600060077e9000003f483f481aac1aac07660766009900990067e9000003f483f4817141714061c061c006500650077e9000003f483f4812d012d004ae04ae003900390067e9000003f483f480e3c0e3c034c034c001a001a0077e9000003f483f48096c096c01f601f6000600060067e9000003f483f481d841d84065e065e008600860067e9000003f483f481aac1aac05740574006000600077e9000003f483f481714171404680468003900390067e9000003f483f4812d012d003480348001900190077e9000003f483f480e3c0e3c023e023e000700070067e9000003f483f481d841d84042c042c004d004d0077e9000003f483f481aac1aac03800380003300330067e9000003f483f481714171402c402c4001a001a0077e9000003f483f4812d012d001fc01fc000600060067e9000003f483f4804ac04ac005a005a000000000137e9000003f483f481d841d8402040204002000200077e9000003f483f481aac1aac01a601a6001300130067e9000003f483f481714171401440144000700070077e9000003f483f48096c096c00580058000000000137e9000003f483f480e3c0e3c00000000000000000257e9000003f483f4812d012d008840884005a005a0077e9000003f483f480e3c0e3c065e065e003a003a0067e9000003f483f48096c096c04260426002100210067e9000003f483f4804ac04ac020a020a000d000d0077e9000003f483f481714171409480948005f005f0077e9000003f483f4812d012d0076a076a004100410067e9000003f483f480e3c0e3c05780578002700270077e9000003f483f48096c096c037e037e001400140067e9000003f483f4804ac04ac01ae01ae000700070067e9000003f483f481aac1aac09420942005f005f0067e9000003f483f481714171407c607c6003f003f0077e9000003f483f4812d012d006180618002700270067e9000003f483f480e3c0e3c04680468001300130077e9000003f483f48096c096c02ba02ba000700070067e9000003f483f481d841d8408840884005800580067e9000003f483f481aac1aac07660766003f003f0077e9000003f483f4817141714061c061c002500250067e9000003f483f4812d012d004ae04ae001300130077e9000003f483f480e3c0e3c034c034c000600060067e9000003f483f481d841d84065e065e003800380077e9000003f483f481aac1aac05740574002600260067e9000003f483f481714171404680468001200120077e9000003f483f4812d012d003480348000600060067e9000003f483f4804ac04ac009a009a000000000127e9000003f483f481d841d84042c042c001f001f0077e9000003f483f481aac1aac03800380001300130067e9000003f483f481714171402c402c4000600060077e9000003f483f48096c096c00c800c8000000000137e9000003f483f481d841d8402040204000c000c0067e9000003f483f481aac1aac01a601a6000600060077e9000003f483f480e3c0e3c009a009a000000000137e9000003f483f4812d012d000000000000000000307e9000003f483f48171417140a8a0a8a000000000067e9000003f483f4812d012d008840884000000000077e9000003f483f480e3c0e3c065e065e000000000067e9000003f483f48096c096c04260426000000000067e9000003f483f4804ac04ac020a020a000000000077e9000003f483f481aac1aac0aee0aee000000000077e9000003f483f481714171409480948000000000067e9000003f483f4812d012d0076a076a000000000077e9000003f483f480e3c0e3c05780578000000000067e9000003f483f48096c096c037e037e000000000067e9000003f483f4804ac04ac01ae01ae000000000077e9000003f483f481d841d840a880a88000000000077e9000003f483f481aac1aac09420942000000000067e9000003f483f481714171407c607c6000000000077e9000003f483f4812d012d006180618000000000067e9000003f483f480e3c0e3c04680468000000000067e9000003f483f48096c096c02ba02ba000000000077e9000003f483f4804ac04ac014401440000000000c7e9000003f483f4800000000000000000000000012b7e9000003f483f481d841d8408840884000000000067e9000003f483f481aac1aac07660766000000000077e9000003f483f4817141714061c061c000000000067e9000003f483f4812d012d004ae04ae000000000067e9000003f483f480e3c0e3c034c034c000000000077e9000003f483f48096c096c01f601f60000000000c7e9000003f483f4804ac04ac00e800e8000000000157e9000003f483f481d841d84065e065e000000000067e9000003f483f481aac1aac05740574000000000077e9000003f483f481714171404680468000000000067e9000003f483f4812d012d003480348000000000067e9000003f483f480e3c0e3c023e023e0000000000d7e9000003f483f48096c096c01520152000000000147e9000003f483f481d841d84042c042c000000000077e9000003f483f481aac1aac03800380000000000067e9000003f483f481714171402c402c4000000000077e9000003f483f4812d012d001fc01fc0000000000c7e9000003f483f480e3c0e3c01580158000000000137e9000003f483f481d841d8402040204000000000077e9000003f483f481aac1aac01a601a6000000000067e9000003f483f4817141714014401440000000000d7e9000003f483f4812d012d000e400e4000000000137e9000003f483f481d841d8400000000000000000267e9000003f483f481aac1aac000000000000000002f7e9000003f483f48171417140000000000000000031
def indices3_7 : ℕ := 0x190190190190190190190d00d00d00d00d00d00190190190190190190190cf0cf0cf0cf0cf0cf0ce0ce0ce0ce0ce0ce0ce0190190190190190190cd0cd0cd0cd0cd0cd0cc0cc0cc0cc0cc0cc0cc0cb0cb0cb0cb0cb0cb0190190190190190190190ca0ca0ca0ca0ca0ca0c90c90c90c90c90c90c90c80c80c80c80c80c80c70c70c70c70c70c701901901901901901901900000000000000000002c02c02c02c02c02c02c04c04c04c04c04c04c06c06c06c06c06c06c06c08a08a08a08a08a08a0190190190190190190190190190190190190190c60c60c60c60c60c60190190190190190190190c50c50c50c50c50c50c40c40c40c40c40c40c40190190190190190190c30c30c30c30c30c30c20c20c20c20c20c20c20c10c10c10c10c10c10190190190190190190190c00c00c00c00c00c00bf0bf0bf0bf0bf0bf0bf0be0be0be0be0be0be0bd0bd0bd0bd0bd0bd0190190190190190190190bc0bc0bc0bc0bc0bc0bb0bb0bb0bb0bb0bb0bb0ba0ba0ba0ba0ba0ba0b90b90b90b90b90b90b90b80b80b80b80b80b801901901901901901900100100100100100100100000000000000000002c02c02c02c02c02c02c04c04c04c04c04c04c06c06c06c06c06c06c06c08a08a08a08a08a08a0190190190190190190190190190190190190190b70b70b70b70b70b70190190190190190190190b60b60b60b60b60b60b50b50b50b50b50b50b50190190190190190190b40b40b40b40b40b40b30b30b30b30b30b30b30b20b20b20b20b20b20190190190190190190190b10b10b10b10b10b10b00b00b00b00b00b00b00af0af0af0af0af0af0ae0ae0ae0ae0ae0ae0190190190190190190190ad0ad0ad0ad0ad0ad0ac0ac0ac0ac0ac0ac0ac0ab0ab0ab0ab0ab0ab0aa0aa0aa0aa0aa0aa0aa0a90a90a90a90a90a90190190190190190190a80a80a80a80a80a80a80a70a70a70a70a70a70a60a60a60a60a60a60a60a50a50a50a50a50a50a40a40a40a40a40a40a406d06d06d06d06d06d01901901901901901900200200200200200200200100100100100100100000000000000000000002c02c02c02c02c02c04c04c04c04c04c04c04c06c06c06c06c06c06c08a08a08a08a08a08a0190190190190190190190a30a30a30a30a30a30190190190190190190190a20a20a20a20a20a20a10a10a10a10a10a10a10190190190190190190a00a00a00a00a00a009f09f09f09f09f09f09f09e09e09e09e09e09e01901901901901901901909d09d09d09d09d09d09c09c09c09c09c09c09c09b09b09b09b09b09b09a09a09a09a09a09a01901901901901901901909909909909909909909809809809809809809809709709709709709709609609609609609609609509509509509509501901901901901901909409409409409409409409309309309309309309209209209209209209209109109109109109109009009009009009009005105105105105105101901901901901901908f08f08f08f08f08f08f08e08e08e08e08e08e08d08d08d08d08d08d08d08c08c08c08c08c08c08b08b08b08b08b08b08b04d04d04d04d04d04d06d06d06d06d06d06d01901901901901901901900200200200200200200100100100100100100100000000000000000002c02c02c02c02c02c02c04c04c04c04c04c04c06c06c06c06c06c06c08a08a08a08a08a08a08a08908908908908908908808808808808808808801901901901901901908708708708708708708708608608608608608608508508508508508501901901901901901901908408408408408408408308308308308308308308208208208208208208108108108108108108101901901901901901908008008008008008007f07f07f07f07f07f07f07e07e07e07e07e07e07d07d07d07d07d07d07d07c07c07c07c07c07c01901901901901901901907b07b07b07b07b07b07a07a07a07a07a07a07907907907907907907907807807807807807807707707707707707707703403403403403403401901901901901901901907607607607607607607507507507507507507407407407407407407407307307307307307307207207207207207207203003003003003003005105105105105105105101901901901901901907107107107107107107007007007007007007006f06f06f06f06f06f06e06e06e06e06e06e06e02d02d02d02d02d02d04d04d04d04d04d04d04d06d06d06d06d06d06d00200200200200200200100100100100100100100000000000000000002c02c02c02c02c02c02c04c04c04c04c04c04c06c06c06c06c06c06c06c06b06b06b06b06b06b06a06a06a06a06a06a06906906906906906906901901901901901901906806806806806806806806706706706706706706606606606606606606606506506506506506501901901901901901906406406406406406406406306306306306306306206206206206206206206106106106106106106006006006006006006001901901901901901905f05f05f05f05f05f05e05e05e05e05e05e05e05d05d05d05d05d05d05c05c05c05c05c05c05c05b05b05b05b05b05b01201201201201201201201901901901901901905a05a05a05a05a05a05905905905905905905905805805805805805805705705705705705705705605605605605605600c00c00c00c00c00c00c03403403403403403401901901901901901905505505505505505505505405405405405405405305305305305305305305205205205205205200700700700700700700703003003003003003005105105105105105105005005005005005005004f04f04f04f04f04f04e04e04e04e04e04e04e00300300300300300302d02d02d02d02d02d02d04d04d04d04d04d04d00200200200200200200100100100100100100100000000000000000002c02c02c02c02c02c02c04c04c04c04c04c04c04b04b04b04b04b04b04b04a04a04a04a04a04a04904904904904904904804804804804804804801901901901901901904704704704704704704704604604604604604604504504504504504504504404404404404404404304304304304304301901901901901901901904204204204204204204104104104104104104104004004004004004003f03f03f03f03f03f03f03e03e03e03e03e03e01a01a01a01a01a01a01901901901901901901903d03d03d03d03d03d03c03c03c03c03c03c03c03b03b03b03b03b03b03a03a03a03a03a03a03a03903903903903903901301301301301301301201201201201201201201901901901901901903803803803803803803803703703703703703703603603603603603603603503503503503503500d00d00d00d00d00d00c00c00c00c00c00c00c03403403403403403403303303303303303303303203203203203203203103103103103103103100800800800800800800700700700700700703003003003003003003002f02f02f02f02f02f02e02e02e02e02e02e02e00400400400400400400300300300300300300302d02d02d02d02d02d00200200200200200200100100100100100100100000000000000000002c02c02c02c02c02c02c02b02b02b02b02b02b02a02a02a02a02a02a02a02902902902902902902802802802802802802702702702702702702701901901901901901902602602602602602602602502502502502502502402402402402402402402302302302302302302202202202202202202102102102102102102101901901901901901902002002002002002002001f01f01f01f01f01f01e01e01e01e01e01e01e01d01d01d01d01d01d01c01c01c01c01c01c01b01b01b01b01b01b01b01a01a01a01a01a01a01901901901901901901901801801801801801801701701701701701701701601601601601601601501501501501501501401401401401401401401301301301301301301201201201201201201201101101101101101101001001001001001001000f00f00f00f00f00f00e00e00e00e00e00e00d00d00d00d00d00d00d00c00c00c00c00c00c00b00b00b00b00b00b00b00a00a00a00a00a00a009009009009009009009008008008008008008007007007007007007006006006006006006006005005005005005005004004004004004004004003003003003003003002002002002002002002001001001001001001000000000000000000
theorem valid3_7 : checkProfile 8 {0,1,2} 209 data3_7 indices3_7 = true := by
  decide +kernel

def data3_8 : ℕ := 0x7e9000000000000000003f4800005eec00006ebe1237e90000009180000048c3f4802465eec01236ebe13e7e9000001308000009843f4804c25eec02616ebe1327e9000001c9800000e4c3f4807265eec03936ebe1297e90000025e0000012f03f4809785eec04bc6ebe1107e9000002e60000017303f480b985eec05cc6ebe0e47e900000358000001ac03f480d605eec06b06ebe0b37e9000003b1800001d8c3f480ec65eec07636ebe086
def indices3_8 : ℕ := 0x7007007007007007007007007007007007007006006006006006006006007007007007007007006006006006006006006005005005005005005007007007007007007006006006006006006006005005005005005005004004004004004004004007007007007007007006006006006006006006005005005005005005004004004004004004003003003003003003003007007007007007007006006006006006006006005005005005005005004004004004004004004003003003003003003002002002002002002007007007007007007007007007007007007007006006006006006006006007007007007007007006006006006006006006005005005005005005007007007007007007006006006006006006006005005005005005005004004004004004004004007007007007007007006006006006006006006005005005005005005004004004004004004003003003003003003003007007007007007007006006006006006006006005005005005005005004004004004004004004003003003003003003002002002002002002007007007007007007007006006006006006006005005005005005005005004004004004004004003003003003003003003002002002002002002001001001001001001007007007007007007007007007007007007007006006006006006006006007007007007007007006006006006006006006005005005005005005007007007007007007006006006006006006006005005005005005005004004004004004004004007007007007007007006006006006006006006005005005005005005004004004004004004003003003003003003003007007007007007007006006006006006006006005005005005005005004004004004004004004003003003003003003002002002002002002007007007007007007007006006006006006006005005005005005005005004004004004004004003003003003003003003002002002002002002001001001001001001007007007007007007007006006006006006006005005005005005005005004004004004004004003003003003003003003002002002002002002001001001001001001000000000000000000000007007007007007007006006006006006006006007007007007007007006006006006006006006005005005005005005007007007007007007006006006006006006006005005005005005005004004004004004004004007007007007007007006006006006006006006005005005005005005004004004004004004003003003003003003003007007007007007007006006006006006006006005005005005005005004004004004004004004003003003003003003002002002002002002007007007007007007007006006006006006006005005005005005005005004004004004004004003003003003003003003002002002002002002001001001001001001007007007007007007007006006006006006006005005005005005005005004004004004004004003003003003003003003002002002002002002001001001001001001000000000000000000000006006006006006006005005005005005005005004004004004004004003003003003003003003002002002002002002001001001001001001000000000000000000000007007007007007007006006006006006006006005005005005005005007007007007007007007006006006006006006005005005005005005004004004004004004004007007007007007007006006006006006006006005005005005005005004004004004004004004003003003003003003007007007007007007006006006006006006006005005005005005005004004004004004004004003003003003003003002002002002002002002007007007007007007006006006006006006005005005005005005005004004004004004004003003003003003003003002002002002002002001001001001001001001007007007007007007006006006006006006005005005005005005005004004004004004004003003003003003003003002002002002002002001001001001001001001000000000000000000006006006006006006005005005005005005005004004004004004004003003003003003003003002002002002002002001001001001001001001000000000000000000005005005005005005004004004004004004004003003003003003003002002002002002002002001001001001001001000000000000000000000007007007007007007006006006006006006005005005005005005005004004004004004004007007007007007007007006006006006006006005005005005005005005004004004004004004003003003003003003007007007007007007007006006006006006006005005005005005005005004004004004004004003003003003003003003002002002002002002007007007007007007006006006006006006006005005005005005005004004004004004004004003003003003003003002002002002002002002001001001001001001007007007007007007006006006006006006006005005005005005005004004004004004004004003003003003003003002002002002002002002001001001001001001000000000000000000006006006006006006006005005005005005005004004004004004004004003003003003003003002002002002002002002001001001001001001000000000000000000005005005005005005005004004004004004004003003003003003003003002002002002002002001001001001001001001000000000000000000004004004004004004003003003003003003003002002002002002002001001001001001001001000000000000000000007007007007007007007006006006006006006005005005005005005004004004004004004004003003003003003003007007007007007007007006006006006006006005005005005005005005004004004004004004003003003003003003002002002002002002002007007007007007007006006006006006006006005005005005005005004004004004004004004003003003003003003002002002002002002001001001001001001001007007007007007007006006006006006006006005005005005005005004004004004004004004003003003003003003002002002002002002001001001001001001001000000000000000000006006006006006006006005005005005005005004004004004004004004003003003003003003002002002002002002001001001001001001001000000000000000000005005005005005005005004004004004004004003003003003003003003002002002002002002001001001001001001000000000000000000000004004004004004004003003003003003003003002002002002002002001001001001001001001000000000000000000003003003003003003002002002002002002002001001001001001001000000000000000000000007007007007007007006006006006006006006005005005005005005004004004004004004003003003003003003003002002002002002002007007007007007007007006006006006006006005005005005005005005004004004004004004003003003003003003002002002002002002002001001001001001001007007007007007007007006006006006006006005005005005005005005004004004004004004003003003003003003002002002002002002002001001001001001001000000000000000000000006006006006006006005005005005005005005004004004004004004003003003003003003002002002002002002002001001001001001001000000000000000000000005005005005005005004004004004004004004003003003003003003002002002002002002001001001001001001001000000000000000000004004004004004004004003003003003003003002002002002002002002001001001001001001000000000000000000003003003003003003003002002002002002002001001001001001001001000000000000000000002002002002002002002001001001001001001000000000000000000
theorem valid3_8 : checkProfile 8 {3} 8 data3_8 indices3_8 = true := by
  decide +kernel

def data3_9 : ℕ := 0x7e9000000000000000003f4800005eec00002c4c0257e90000009180000048c3f4802465eec00fe2c4c0237e9000001308000009843f4804c25eec02192c4c0187e9000001c9800000e4c3f4807265eec03332c4c0147e90000025e0000012f03f4809785eec04482c4c00d7e9000002e60000017303f480b985eec054b2c4c0067e9000000000000000003f4800005eec0000281402c7e90000009180000048c3f4802465eec00d228140297e9000001308000009843f4804c25eec01c4281401f7e9000001c9800000e4c3f4807265eec02bf281401a7e90000025e0000012f03f4809785eec03ba28140147e9000002e60000017303f480b985eec04a9281400c7e900000358000001ac03f480d605eec057b28140067e9000000000000000003f4800005eec000022a40337e90000009180000048c3f4802465eec009f22a402f7e9000001308000009843f4804c25eec016222a40267e9000001c9800000e4c3f4807265eec023722a40207e90000025e0000012f03f4809785eec031222a401b7e9000002e60000017303f480b985eec03e622a40127e900000358000001ac03f480d605eec04a622a400c7e9000003b1800001d8c3f480ec65eec054722a40077e9000000000000000003f4800005eec00001c5002c7e90000009180000048c3f4802465eec00731c500357e9000001308000009843f4804c25eec01011c5002d7e9000001c9800000e4c3f4807265eec01a91c500267e90000025e0000012f03f4809785eec025e1c500227e9000002e60000017303f480b985eec03101c500187e900000358000001ac03f480d605eec03b81c500127e9000003b1800001d8c3f480ec65eec04471c5000e7e9000000000000000003f4800005eec000015600257e90000009180000048c3f4802465eec004e156002d7e9000001308000009843f4804c25eec00af15600337e9000001c9800000e4c3f4807265eec0124156002e7e90000025e0000012f03f4809785eec01ab15600277e9000002e60000017303f480b985eec023615600207e900000358000001ac03f480d605eec02be156001b7e9000003b1800001d8c3f480ec65eec033215600137e9000000000000000003f4800005eec00000e280207e90000009180000048c3f4802465eec002e0e280277e9000001308000009843f4804c25eec00680e2802e7e9000001c9800000e4c3f4807265eec00af0e280337e90000025e0000012f03f4809785eec01030e2802d7e9000002e60000017303f480b985eec01610e280277e900000358000001ac03f480d605eec01c20e280207e9000003b1800001d8c3f480ec65eec02160e280187e9000000000000000003f4800005eec000006ea01a7e90000009180000048c3f4802465eec001406ea0217e9000001308000009843f4804c25eec002d06ea0267e9000001c9800000e4c3f4807265eec004e06ea02e7e90000025e0000012f03f4809785eec007406ea0327e9000002e60000017303f480b985eec00a006ea02c7e900000358000001ac03f480d605eec00d506ea0287e9000003b1800001d8c3f480ec65eec010106ea0207e9000000000000000003f4800005eec000000000147e90000009180000048c3f4802465eec000000000197e9000001308000009843f4804c25eec000000000217e9000001c9800000e4c3f4807265eec000000000267e90000025e0000012f03f4809785eec0000000002c7e9000002e60000017303f480b985eec000000000357e900000358000001ac03f480d605eec0000000002c7e9000003b1800001d8c3f480ec65eec00000000026
def indices3_9 : ℕ := 0x3c03c03c03c03c03c03c03c03c03c03c03c03c03b03b03b03b03b03b03b03c03c03c03c03c03c03b03b03b03b03b03b03b03a03a03a03a03a03a03c03c03c03c03c03c03b03b03b03b03b03b03b03a03a03a03a03a03a03903903903903903903903c03c03c03c03c03c03b03b03b03b03b03b03b03a03a03a03a03a03a03903903903903903903803803803803803803803c03c03c03c03c03c03b03b03b03b03b03b03b03a03a03a03a03a03a03903903903903903903903803803803803803803703703703703703703603603603603603603603603603603603603603503503503503503503503603603603603603603503503503503503503503403403403403403403603603603603603603503503503503503503503403403403403403403303303303303303303303603603603603603603503503503503503503503403403403403403403303303303303303303203203203203203203203603603603603603603503503503503503503503403403403403403403303303303303303303303203203203203203203103103103103103103603603603603603603603503503503503503503403403403403403403403303303303303303303203203203203203203203103103103103103103003003003003003002f02f02f02f02f02f02f02f02f02f02f02f02f02e02e02e02e02e02e02e02f02f02f02f02f02f02e02e02e02e02e02e02e02d02d02d02d02d02d02f02f02f02f02f02f02e02e02e02e02e02e02e02d02d02d02d02d02d02c02c02c02c02c02c02c02f02f02f02f02f02f02e02e02e02e02e02e02e02d02d02d02d02d02d02c02c02c02c02c02c02b02b02b02b02b02b02b02f02f02f02f02f02f02e02e02e02e02e02e02e02d02d02d02d02d02d02c02c02c02c02c02c02c02b02b02b02b02b02b02a02a02a02a02a02a02f02f02f02f02f02f02f02e02e02e02e02e02e02d02d02d02d02d02d02d02c02c02c02c02c02c02b02b02b02b02b02b02b02a02a02a02a02a02a02902902902902902902f02f02f02f02f02f02f02e02e02e02e02e02e02d02d02d02d02d02d02d02c02c02c02c02c02c02b02b02b02b02b02b02b02a02a02a02a02a02a02902902902902902902802802802802802802802702702702702702702602602602602602602602702702702702702702602602602602602602602502502502502502502702702702702702702602602602602602602602502502502502502502402402402402402402402702702702702702702602602602602602602602502502502502502502402402402402402402302302302302302302302702702702702702702602602602602602602602502502502502502502402402402402402402402302302302302302302202202202202202202702702702702702702702602602602602602602502502502502502502502402402402402402402302302302302302302302202202202202202202102102102102102102702702702702702702702602602602602602602502502502502502502502402402402402402402302302302302302302302202202202202202202102102102102102102002002002002002002002602602602602602602502502502502502502502402402402402402402302302302302302302302202202202202202202102102102102102102002002002002002002001f01f01f01f01f01f01e01e01e01e01e01e01e01d01d01d01d01d01d01f01f01f01f01f01f01f01e01e01e01e01e01e01d01d01d01d01d01d01c01c01c01c01c01c01c01f01f01f01f01f01f01e01e01e01e01e01e01e01d01d01d01d01d01d01c01c01c01c01c01c01c01b01b01b01b01b01b01f01f01f01f01f01f01e01e01e01e01e01e01e01d01d01d01d01d01d01c01c01c01c01c01c01c01b01b01b01b01b01b01a01a01a01a01a01a01a01f01f01f01f01f01f01e01e01e01e01e01e01d01d01d01d01d01d01d01c01c01c01c01c01c01b01b01b01b01b01b01b01a01a01a01a01a01a01901901901901901901901f01f01f01f01f01f01e01e01e01e01e01e01d01d01d01d01d01d01d01c01c01c01c01c01c01b01b01b01b01b01b01b01a01a01a01a01a01a01901901901901901901901801801801801801801e01e01e01e01e01e01d01d01d01d01d01d01d01c01c01c01c01c01c01b01b01b01b01b01b01b01a01a01a01a01a01a01901901901901901901901801801801801801801d01d01d01d01d01d01c01c01c01c01c01c01c01b01b01b01b01b01b01a01a01a01a01a01a01a01901901901901901901801801801801801801801701701701701701701601601601601601601501501501501501501501401401401401401401701701701701701701701601601601601601601501501501501501501501401401401401401401301301301301301301701701701701701701701601601601601601601501501501501501501501401401401401401401301301301301301301301201201201201201201701701701701701701601601601601601601601501501501501501501401401401401401401401301301301301301301201201201201201201201101101101101101101701701701701701701601601601601601601601501501501501501501401401401401401401401301301301301301301201201201201201201201101101101101101101001001001001001001601601601601601601601501501501501501501401401401401401401401301301301301301301201201201201201201201101101101101101101001001001001001001501501501501501501501401401401401401401301301301301301301301201201201201201201101101101101101101101001001001001001001401401401401401401301301301301301301301201201201201201201101101101101101101101001001001001001000f00f00f00f00f00f00f00e00e00e00e00e00e00d00d00d00d00d00d00c00c00c00c00c00c00c00b00b00b00b00b00b00f00f00f00f00f00f00f00e00e00e00e00e00e00d00d00d00d00d00d00d00c00c00c00c00c00c00b00b00b00b00b00b00a00a00a00a00a00a00a00f00f00f00f00f00f00e00e00e00e00e00e00e00d00d00d00d00d00d00c00c00c00c00c00c00c00b00b00b00b00b00b00a00a00a00a00a00a00900900900900900900900f00f00f00f00f00f00e00e00e00e00e00e00e00d00d00d00d00d00d00c00c00c00c00c00c00c00b00b00b00b00b00b00a00a00a00a00a00a00900900900900900900900800800800800800800e00e00e00e00e00e00e00d00d00d00d00d00d00c00c00c00c00c00c00c00b00b00b00b00b00b00a00a00a00a00a00a00900900900900900900900800800800800800800d00d00d00d00d00d00d00c00c00c00c00c00c00b00b00b00b00b00b00b00a00a00a00a00a00a00900900900900900900800800800800800800800c00c00c00c00c00c00b00b00b00b00b00b00b00a00a00a00a00a00a00900900900900900900900800800800800800800b00b00b00b00b00b00a00a00a00a00a00a00a009009009009009009008008008008008008008007007007007007007006006006006006006006005005005005005005004004004004004004003003003003003003003002002002002002002007007007007007007007006006006006006006005005005005005005005004004004004004004003003003003003003002002002002002002002001001001001001001007007007007007007007006006006006006006005005005005005005005004004004004004004003003003003003003002002002002002002002001001001001001001000000000000000000000006006006006006006005005005005005005005004004004004004004003003003003003003002002002002002002002001001001001001001000000000000000000000005005005005005005004004004004004004004003003003003003003002002002002002002001001001001001001001000000000000000000004004004004004004004003003003003003003002002002002002002002001001001001001001000000000000000000003003003003003003003002002002002002002001001001001001001001000000000000000000002002002002002002002001001001001001001000000000000000000
theorem valid3_9 : checkProfile 8 {0,3} 61 data3_9 indices3_9 = true := by
  decide +kernel

def data3_10 : ℕ := 0x7e9000000000000000003f480000000000003f480147e9000000000000000003f48000004a00000419801a7e90000009180000048c3f480000000000003f480197e9000000000000000003f48000009740000440201f7e90000009180000048c3f48002804a0001441980207e9000001308000009843f480000000000003f480217e9000000000000000003f4800000e440000466a0247e90000009180000048c3f48005c0974002e44020287e9000001308000009843f48005a04a0002d41980287e9000001c9800000e4c3f480000000000003f480267e9000000000000000003f48000012dc000048b602a7e90000009180000048c3f48009a0e44004d466a0307e9000001308000009843f4800ce09740067440202d7e9000001c9800000e4c3f48009c04a0004e419802b7e90000025e0000012f03f480000000000003f4802e7e9000000000000000003f4800001d8c00004e0e0267e90000009180000048c3f4801fa1d8c00fd4e0e0217e9000001308000009843f4804341d8c021a4e0e0197e9000001c9800000e4c3f4806661d8c03334e0e0137e90000025e0000012f03f4808921d8c04494e0e00d7e9000002e60000017303f480a981d8c054c4e0e0067e9000000000000000003f4800001ab800004ca402f7e90000009180000048c3f48019c1ab800ce4ca40267e9000001308000009843f48038a1ab801c54ca40217e9000001c9800000e4c3f48057a1ab802bd4ca40197e90000025e0000012f03f4807741ab803ba4ca40127e9000002e60000017303f4809561ab804ab4ca400e7e900000358000001ac03f480af61ab8057b4ca40067e9000000000000000003f480000171400004ad20337e90000009180000048c3f4801361714009b4ad202f7e9000001308000009843f4802c6171401634ad20267e9000001c9800000e4c3f48046a171402354ad20217e90000025e0000012f03f480622171403114ad20197e9000002e60000017303f4807d2171403e94ad20137e900000358000001ac03f48094c171404a64ad200d7e9000003b1800001d8c3f480a8c171405464ad20077e90000009180000048c3f4800e212dc007148b60377e9000001308000009843f48020412dc010248b602b7e9000001c9800000e4c3f48035212dc01a948b60287e90000025e0000012f03f4804ba12dc025d48b601f7e9000002e60000017303f48062c12dc031648b601b7e900000358000001ac03f48077012dc03b848b60137e9000003b1800001d8c3f48088a12dc044548b600d7e9000001308000009843f48015c0e4400ae466a0317e9000001c9800000e4c3f4802480e440124466a02f7e90000025e0000012f03f4803520e4401a9466a0267e9000002e60000017303f4804780e44023c466a01f7e900000358000001ac03f48057e0e4402bf466a01b7e9000003b1800001d8c3f4806620e440331466a0127e9000001c9800000e4c3f480160097400b044020347e90000025e0000012f03f48020209740101440202e7e9000002e60000017303f4802cc0974016644020267e900000358000001ac03f480386097401c3440201f7e9000003b1800001d8c3f48042c0974021644020197e90000025e0000012f03f4800e804a0007441980377e9000002e60000017303f48014404a000a2419802a7e900000358000001ac03f4801aa04a000d541980287e9000003b1800001d8c3f48020004a00100419801f7e9000002e60000017303f480000000000003f480337e900000358000001ac03f480000000000003f4802b7e9000003b1800001d8c3f480000000000003f48028
def indices3_10 : ℕ := 0x2002002002002002002003203203203203203201801801801801801801803603603603603603603103103103103103103101101101101101101103903903903903903903503503503503503503503003003003003003000b00b00b00b00b00b00b03b03b03b03b03b03b03803803803803803803803403403403403403402f02f02f02f02f02f00600600600600600600603c03c03c03c03c03c03a03a03a03a03a03a03a03703703703703703703303303303303303303302e02e02e02e02e02e00200200200200200202702702702702702702702002002002002002001f01f01f01f01f01f01f03203203203203203201801801801801801801801701701701701701703603603603603603603103103103103103103101101101101101101101001001001001001001003903903903903903903503503503503503503503003003003003003000b00b00b00b00b00b00a00a00a00a00a00a00a03b03b03b03b03b03b03803803803803803803803403403403403403402f02f02f02f02f02f02f00600600600600600600500500500500500503c03c03c03c03c03c03c03a03a03a03a03a03a03703703703703703703703303303303303303302e02e02e02e02e02e02e00200200200200200200100100100100100102d02d02d02d02d02d02d02702702702702702702602602602602602602602002002002002002001f01f01f01f01f01f01f01e01e01e01e01e01e03203203203203203201801801801801801801801701701701701701701601601601601601601603603603603603603603103103103103103103101101101101101101101001001001001001000f00f00f00f00f00f00f03903903903903903903503503503503503503503003003003003003000b00b00b00b00b00b00b00a00a00a00a00a00a00900900900900900903b03b03b03b03b03b03b03803803803803803803403403403403403403402f02f02f02f02f02f00600600600600600600600500500500500500500400400400400400403c03c03c03c03c03c03c03a03a03a03a03a03a03703703703703703703703303303303303303302e02e02e02e02e02e02e00200200200200200200100100100100100100000000000000000000002d02d02d02d02d02d02c02c02c02c02c02c02c02702702702702702702602602602602602602602502502502502502502002002002002002001f01f01f01f01f01f01f01e01e01e01e01e01e01d01d01d01d01d01d01d03203203203203203201801801801801801801801701701701701701701601601601601601601501501501501501501503603603603603603603103103103103103103101101101101101101101001001001001001001000f00f00f00f00f00f00e00e00e00e00e00e03903903903903903903903503503503503503503003003003003003003000b00b00b00b00b00b00a00a00a00a00a00a00a00900900900900900900800800800800800803b03b03b03b03b03b03b03803803803803803803403403403403403403402f02f02f02f02f02f00600600600600600600600500500500500500500400400400400400400300300300300300300303a03a03a03a03a03a03703703703703703703703303303303303303302e02e02e02e02e02e02e00200200200200200200100100100100100100000000000000000000002d02d02d02d02d02d02c02c02c02c02c02c02c02b02b02b02b02b02b02702702702702702702702602602602602602602502502502502502502402402402402402402402002002002002002001f01f01f01f01f01f01f01e01e01e01e01e01e01d01d01d01d01d01d01d01c01c01c01c01c01c03203203203203203201801801801801801801801701701701701701701601601601601601601601501501501501501501401401401401401401403603603603603603603103103103103103101101101101101101101101001001001001001000f00f00f00f00f00f00f00e00e00e00e00e00e00d00d00d00d00d00d00d03903903903903903903503503503503503503003003003003003003000b00b00b00b00b00b00a00a00a00a00a00a00a00900900900900900900800800800800800800800700700700700700703803803803803803803403403403403403403402f02f02f02f02f02f00600600600600600600600500500500500500500400400400400400400400300300300300300303703703703703703703303303303303303303302e02e02e02e02e02e00200200200200200200200100100100100100100000000000000000000002d02d02d02d02d02d02c02c02c02c02c02c02b02b02b02b02b02b02b02a02a02a02a02a02a02702702702702702702702602602602602602602502502502502502502502402402402402402402302302302302302302002002002002002002001f01f01f01f01f01f01e01e01e01e01e01e01e01d01d01d01d01d01d01c01c01c01c01c01c01c01b01b01b01b01b01b03203203203203203201801801801801801801801701701701701701701601601601601601601601501501501501501501401401401401401401401301301301301301303603603603603603603103103103103103103101101101101101101101001001001001001001000f00f00f00f00f00f00e00e00e00e00e00e00e00d00d00d00d00d00d00c00c00c00c00c00c03503503503503503503503003003003003003000b00b00b00b00b00b00b00a00a00a00a00a00a00900900900900900900900800800800800800800700700700700700703403403403403403403402f02f02f02f02f02f00600600600600600600600500500500500500500400400400400400400400300300300300300303303303303303303302e02e02e02e02e02e02e00200200200200200200100100100100100100100000000000000000002d02d02d02d02d02d02d02c02c02c02c02c02c02b02b02b02b02b02b02a02a02a02a02a02a02a02902902902902902902702702702702702702702602602602602602602502502502502502502502402402402402402402302302302302302302202202202202202202202002002002002002001f01f01f01f01f01f01f01e01e01e01e01e01e01d01d01d01d01d01d01d01c01c01c01c01c01c01b01b01b01b01b01b01a01a01a01a01a01a01a03203203203203203201801801801801801801801701701701701701701601601601601601601601501501501501501501401401401401401401301301301301301301301201201201201201203103103103103103103101101101101101101101001001001001001001000f00f00f00f00f00f00e00e00e00e00e00e00d00d00d00d00d00d00d00c00c00c00c00c00c03003003003003003003000b00b00b00b00b00b00a00a00a00a00a00a00a00900900900900900900800800800800800800700700700700700700702f02f02f02f02f02f00600600600600600600600500500500500500500400400400400400400400300300300300300302e02e02e02e02e02e00200200200200200200200100100100100100100000000000000000000002d02d02d02d02d02d02c02c02c02c02c02c02c02b02b02b02b02b02b02a02a02a02a02a02a02902902902902902902902802802802802802802702702702702702702702602602602602602602502502502502502502502402402402402402402302302302302302302202202202202202202202102102102102102102002002002002002002001f01f01f01f01f01f01e01e01e01e01e01e01e01d01d01d01d01d01d01c01c01c01c01c01c01b01b01b01b01b01b01b01a01a01a01a01a01a01901901901901901901901801801801801801801701701701701701701701601601601601601601501501501501501501401401401401401401401301301301301301301201201201201201201201101101101101101101001001001001001001000f00f00f00f00f00f00e00e00e00e00e00e00d00d00d00d00d00d00d00c00c00c00c00c00c00b00b00b00b00b00b00b00a00a00a00a00a00a009009009009009009009008008008008008008007007007007007007006006006006006006006005005005005005005004004004004004004004003003003003003003002002002002002002002001001001001001001000000000000000000
theorem valid3_10 : checkProfile 8 {1,3} 61 data3_10 indices3_10 = true := by
  decide +kernel

def data3_11 : ℕ := 0x7e9000000000000000003f480000171400000a8a0077e9000000000000000003f48000012dc000008880067e90000009180000048c3f4800e212dc005908880077e9000000000000000003f4800000e44000006620067e90000009180000048c3f48009a0e44003b06620077e9000001308000009843f48015c0e44008706620067e9000000000000000003f48000009740000042e0067e90000009180000048c3f48005c09740022042e0077e9000001308000009843f4800ce0974004d042e0067e9000001c9800000e4c3f4801600974008a042e0077e9000000000000000003f48000004a0000002040067e90000009180000048c3f48002804a0000e02040077e9000001308000009843f48005a04a0002002040067e9000001c9800000e4c3f48009c04a0003b02040067e90000025e0000012f03f4800e804a0005a02040077e9000000000000000003f4800001ab800000af40077e9000000000000000003f48000017140000094a0067e90000009180000048c3f4801361714005e094a0077e9000000000000000003f48000012dc0000076e0067e90000009180000048c3f4800e212dc0040076e0077e9000001308000009843f48020412dc009a076e0067e9000000000000000003f4800000e440000057c0067e90000009180000048c3f48009a0e440028057c0077e9000001308000009843f48015c0e440060057c0067e9000001c9800000e4c3f4802480e4400b1057c0077e9000000000000000003f4800000974000003880067e90000009180000048c3f48005c0974001503880077e9000001308000009843f4800ce0974003303880067e9000001c9800000e4c3f4801600974006303880067e90000025e0000012f03f4802020974009a03880077e9000000000000000003f48000004a0000001aa0067e90000009180000048c3f48002804a0000701aa0077e9000001308000009843f48005a04a0001301aa0067e9000001c9800000e4c3f48009c04a0002701aa0077e90000025e0000012f03f4800e804a0004001aa0067e9000002e60000017303f48014404a0006101aa0067e9000000000000000003f4800001d8c00000a8e0077e9000000000000000003f4800001ab80000094c0067e90000009180000048c3f48019c1ab8005e094c0077e9000000000000000003f4800001714000007c80067e90000009180000048c3f4801361714003e07c80077e9000001308000009843f4802c6171400a007c80067e9000000000000000003f48000012dc000006200067e90000009180000048c3f4800e212dc002606200077e9000001308000009843f48020412dc006606200067e9000001c9800000e4c3f48035212dc00c206200077e9000000000000000003f4800000e440000046e0067e90000009180000048c3f48009a0e440014046e0077e9000001308000009843f48015c0e440039046e0067e9000001c9800000e4c3f4802480e440076046e0067e90000025e0000012f03f4803520e4400c1046e0077e9000000000000000003f4800000974000002c60067e90000009180000048c3f48005c0974000702c60077e9000001308000009843f4800ce0974001902c60067e9000001c9800000e4c3f4801600974003b02c60077e90000025e0000012f03f4802020974006602c60067e9000002e60000017303f4802cc097400a302c60067e9000000000000000003f48000004a0000001420077e90000009180000048c3f48002804a0000001420067e9000001308000009843f48005a04a0000601420077e9000001c9800000e4c3f48009c04a0001301420067e90000025e0000012f03f4800e804a0002601420077e9000002e60000017303f48014404a0004001420067e900000358000001ac03f4801aa04a0006101420067e9000000000000000003f4800000000000000000147e9000000000000000003f4800001d8c0000088c0067e90000009180000048c3f4801fa1d8c005a088c0077e9000000000000000003f4800001ab8000007700067e90000009180000048c3f48019c1ab8003e07700077e9000001308000009843f48038a1ab8009a07700067e9000000000000000003f4800001714000006200067e90000009180000048c3f4801361714002406200077e9000001308000009843f4802c61714006606200067e9000001c9800000e4c3f48046a171400c006200077e9000000000000000003f48000012dc000004b80067e90000009180000048c3f4800e212dc001204b80077e9000001308000009843f48020412dc003904b80067e9000001c9800000e4c3f48035212dc007a04b80067e90000025e0000012f03f4804ba12dc00ce04b80077e9000000000000000003f4800000e44000003520067e90000009180000048c3f48009a0e44000603520077e9000001308000009843f48015c0e44001903520067e9000001c9800000e4c3f4802480e44004103520077e90000025e0000012f03f4803520e44007a03520067e9000002e60000017303f4804780e4400c303520067e9000000000000000003f4800000974000002040077e90000009180000048c3f48005c0974000002040067e9000001308000009843f4800ce0974000602040077e9000001c9800000e4c3f4801600974001a02040067e90000025e0000012f03f4802020974003902040077e9000002e60000017303f4802cc0974006802040067e900000358000001ac03f4803860974009b02040067e9000000000000000003f48000004a0000000e80077e90000009180000048c3f48002804a0000000e80067e9000001308000009843f48005a04a0000000e80077e9000001c9800000e4c3f48009c04a0000600e80067e90000025e0000012f03f4800e804a0001300e80077e9000002e60000017303f48014404a0002600e80067e900000358000001ac03f4801aa04a0004100e80067e9000003b1800001d8c3f48020004a0005a00e80077e90000009180000048c3f4800000000000000000197e9000000000000000003f4800001d8c000006620067e90000009180000048c3f4801fa1d8c003b06620077e9000001308000009843f4804341d8c008906620067e9000000000000000003f4800001ab80000057a0077e90000009180000048c3f48019c1ab80026057a0067e9000001308000009843f48038a1ab80062057a0067e9000001c9800000e4c3f48057a1ab800af057a0077e9000000000000000003f48000017140000046a0067e90000009180000048c3f48013617140012046a0077e9000001308000009843f4802c61714003b046a0067e9000001c9800000e4c3f48046a17140074046a0077e90000025e0000012f03f480622171400c3046a0067e9000000000000000003f48000012dc000003500067e90000009180000048c3f4800e212dc000603500077e9000001308000009843f48020412dc001b03500067e9000001c9800000e4c3f48035212dc004103500077e90000025e0000012f03f4804ba12dc007c03500067e9000002e60000017303f48062c12dc00c303500077e9000000000000000003f4800000e44000002440067e90000009180000048c3f48009a0e44000002440067e9000001308000009843f48015c0e44000702440077e9000001c9800000e4c3f4802480e44001b02440067e90000025e0000012f03f4803520e44004102440077e9000002e60000017303f4804780e44007602440067e900000358000001ac03f48057e0e4400b002440077e9000000000000000003f48000009740000015c0067e90000009180000048c3f48005c09740000015c0067e9000001308000009843f4800ce09740000015c0077e9000001c9800000e4c3f48016009740007015c0067e90000025e0000012f03f48020209740019015c0077e9000002e60000017303f4802cc0974003b015c0067e900000358000001ac03f48038609740061015c0077e9000003b1800001d8c3f48042c09740089015c0067e90000009180000048c3f48002804a00000009a0067e9000001308000009843f48005a04a00000009a0077e9000001c9800000e4c3f48009c04a00000009a0067e90000025e0000012f03f4800e804a00006009a0077e9000002e60000017303f48014404a00013009a0067e900000358000001ac03f4801aa04a00027009a0077e9000003b1800001d8c3f48020004a0003a009a0067e9000001308000009843f4800000000000000000217e9000000000000000003f4800001d8c0000042c0067e90000009180000048c3f4801fa1d8c0021042c0067e9000001308000009843f4804341d8c004e042c0077e9000001c9800000e4c3f4806661d8c0089042c0067e9000000000000000003f4800001ab8000003840077e90000009180000048c3f48019c1ab8001303840067e9000001308000009843f48038a1ab8003403840077e9000001c9800000e4c3f48057a1ab8006103840067e90000025e0000012f03f4807741ab8009c03840067e9000000000000000003f4800001714000002c20077e90000009180000048c3f4801361714000602c20067e9000001308000009843f4802c61714001a02c20077e9000001c9800000e4c3f48046a1714003a02c20067e90000025e0000012f03f4806221714006802c20077e9000002e60000017303f4807d2171400a102c20067e9000000000000000003f48000012dc000002020067e90000009180000048c3f4800e212dc000002020077e9000001308000009843f48020412dc000702020067e9000001c9800000e4c3f48035212dc001a02020077e90000025e0000012f03f4804ba12dc003b02020067e9000002e60000017303f48062c12dc006802020077e900000358000001ac03f48077012dc009b02020067e9000000000000000003f4800000e440000015c0067e90000009180000048c3f48009a0e440000015c0077e9000001308000009843f48015c0e440000015c0067e9000001c9800000e4c3f4802480e440007015c0077e90000025e0000012f03f4803520e44001a015c0067e9000002e60000017303f4804780e44003b015c0077e900000358000001ac03f48057e0e440062015c0067e9000003b1800001d8c3f4806620e440088015c0067e90000009180000048c3f48005c0974000000ce0077e9000001308000009843f4800ce0974000000ce0067e9000001c9800000e4c3f4801600974000000ce0077e90000025e0000012f03f4802020974000600ce0067e9000002e60000017303f4802cc0974001a00ce0077e900000358000001ac03f4803860974003400ce0067e9000003b1800001d8c3f48042c0974004e00ce0067e9000001308000009843f48005a04a00000005a0077e9000001c9800000e4c3f48009c04a00000005a0067e90000025e0000012f03f4800e804a00000005a0077e9000002e60000017303f48014404a00006005a0067e900000358000001ac03f4801aa04a00014005a0077e9000003b1800001d8c3f48020004a00020005a0067e9000001c9800000e4c3f4800000000000000000267e9000000000000000003f4800001d8c000002020077e90000009180000048c3f4801fa1d8c000e02020067e9000001308000009843f4804341d8c002002020067e9000001c9800000e4c3f4806661d8c003b02020077e90000025e0000012f03f4808921d8c005b02020067e9000000000000000003f4800001ab8000001a80077e90000009180000048c3f48019c1ab8000701a80067e9000001308000009843f48038a1ab8001301a80077e9000001c9800000e4c3f48057a1ab8002701a80067e90000025e0000012f03f4807741ab8004101a80067e9000002e60000017303f4809561ab8006001a80077e9000000000000000003f4800001714000001400067e90000009180000048c3f4801361714000001400077e9000001308000009843f4802c61714000601400067e9000001c9800000e4c3f48046a1714001301400077e90000025e0000012f03f4806221714002701400067e9000002e60000017303f4807d21714004001400067e900000358000001ac03f48094c1714006101400077e9000000000000000003f48000012dc000000e60067e90000009180000048c3f4800e212dc000000e60077e9000001308000009843f48020412dc000000e60067e9000001c9800000e4c3f48035212dc000600e60077e90000025e0000012f03f4804ba12dc001400e60067e9000002e60000017303f48062c12dc002700e60067e900000358000001ac03f48077012dc004100e60077e9000003b1800001d8c3f48088a12dc005b00e60067e90000009180000048c3f48009a0e440000009a0077e9000001308000009843f48015c0e440000009a0067e9000001c9800000e4c3f4802480e440000009a0077e90000025e0000012f03f4803520e440007009a0067e9000002e60000017303f4804780e440014009a0067e900000358000001ac03f48057e0e440028009a0077e9000003b1800001d8c3f4806620e44003b009a0067e9000001308000009843f4800ce09740000005a0077e9000001c9800000e4c3f48016009740000005a0067e90000025e0000012f03f48020209740000005a0077e9000002e60000017303f4802cc09740007005a0067e900000358000001ac03f48038609740014005a0067e9000003b1800001d8c3f48042c09740021005a0077e9000001c9800000e4c3f48009c04a0000000260067e90000025e0000012f03f4800e804a0000000260077e9000002e60000017303f48014404a0000000260067e900000358000001ac03f4801aa04a0000700260077e9000003b1800001d8c3f48020004a0000d00260067e90000025e0000012f03f48000000000000000002e7e9000000000000000003f4800001d8c000000000067e90000009180000048c3f4801fa1d8c000000000077e9000001308000009843f4804341d8c000000000067e9000001c9800000e4c3f4806661d8c000000000067e90000025e0000012f03f4808921d8c000000000077e9000002e60000017303f480a981d8c000000000067e9000000000000000003f4800001ab8000000000077e90000009180000048c3f48019c1ab8000000000067e9000001308000009843f48038a1ab8000000000077e9000001c9800000e4c3f48057a1ab8000000000067e90000025e0000012f03f4807741ab8000000000067e9000002e60000017303f4809561ab8000000000077e900000358000001ac03f480af61ab8000000000067e9000000000000000003f4800001714000000000077e90000009180000048c3f4801361714000000000067e9000001308000009843f4802c61714000000000077e9000001c9800000e4c3f48046a1714000000000067e90000025e0000012f03f4806221714000000000067e9000002e60000017303f4807d21714000000000077e900000358000001ac03f48094c1714000000000067e9000003b1800001d8c3f480a8c1714000000000077e90000009180000048c3f4800e212dc000000000067e9000001308000009843f48020412dc000000000077e9000001c9800000e4c3f48035212dc000000000067e90000025e0000012f03f4804ba12dc000000000067e9000002e60000017303f48062c12dc000000000077e900000358000001ac03f48077012dc000000000067e9000003b1800001d8c3f48088a12dc000000000077e9000001308000009843f48015c0e44000000000067e9000001c9800000e4c3f4802480e44000000000077e90000025e0000012f03f4803520e44000000000067e9000002e60000017303f4804780e44000000000067e900000358000001ac03f48057e0e44000000000077e9000003b1800001d8c3f4806620e44000000000067e9000001c9800000e4c3f4801600974000000000077e90000025e0000012f03f4802020974000000000067e9000002e60000017303f4802cc0974000000000077e900000358000001ac03f4803860974000000000067e9000003b1800001d8c3f48042c0974000000000067e90000025e0000012f03f4800e804a0000000000077e9000002e60000017303f48014404a0000000000067e900000358000001ac03f4801aa04a0000000000077e9000003b1800001d8c3f48020004a0000000000067e9000002e60000017303f4800000000000000000337e900000358000001ac03f48000000000000000002b7e9000003b1800001d8c3f480000000000000000028
def indices3_11 : ℕ := 0x11411411411411411411411311311311311311311211211211211211211211111111111111111111011011011011011011010f10f10f10f10f10f10e10e10e10e10e10e10d10d10d10d10d10d10d10c10c10c10c10c10c10b10b10b10b10b10b10b10a10a10a10a10a10a1091091091091091091091081081081081081081071071071071071071061061061061061061060d40d40d40d40d40d40b00b00b00b00b00b00b008708708708708708705b05b05b05b05b05b05b02e02e02e02e02e02e0020020020020020021051051051051051051051041041041041041041031031031031031031031021021021021021021011011011011011011011001001001001001000ff0ff0ff0ff0ff0ff0fe0fe0fe0fe0fe0fe0fe0fd0fd0fd0fd0fd0fd0fc0fc0fc0fc0fc0fc0fc0fb0fb0fb0fb0fb0fb0fa0fa0fa0fa0fa0fa0fa0f90f90f90f90f90f90f80f80f80f80f80f80f70f70f70f70f70f70f70f60f60f60f60f60f60f50f50f50f50f50f50f50f40f40f40f40f40f40f30f30f30f30f30f30f30f20f20f20f20f20f20f10f10f10f10f10f10d40d40d40d40d40d40d40b00b00b00b00b00b008708708708708708708705b05b05b05b05b05b02e02e02e02e02e02e02e0020020020020020020010010010010010010f00f00f00f00f00f00f00ef0ef0ef0ef0ef0ef0ee0ee0ee0ee0ee0ee0ee0ed0ed0ed0ed0ed0ed0ec0ec0ec0ec0ec0ec0ec0eb0eb0eb0eb0eb0eb0ea0ea0ea0ea0ea0ea0e90e90e90e90e90e90e90e80e80e80e80e80e80e70e70e70e70e70e70e70e60e60e60e60e60e60e50e50e50e50e50e50e50e40e40e40e40e40e40e30e30e30e30e30e30e20e20e20e20e20e20e20e10e10e10e10e10e10e00e00e00e00e00e00e00df0df0df0df0df0df0de0de0de0de0de0de0de0dd0dd0dd0dd0dd0dd0dc0dc0dc0dc0dc0dc0db0db0db0db0db0db0db0da0da0da0da0da0da0d90d90d90d90d90d90d90d80d80d80d80d80d80d70d70d70d70d70d70d70d60d60d60d60d60d60d50d50d50d50d50d50d40d40d40d40d40d40d40b00b00b00b00b00b008708708708708708708705b05b05b05b05b05b02e02e02e02e02e02e02e0020020020020020020010010010010010010000000000000000000000d30d30d30d30d30d30d20d20d20d20d20d20d20d10d10d10d10d10d10d00d00d00d00d00d00d00cf0cf0cf0cf0cf0cf0ce0ce0ce0ce0ce0ce0cd0cd0cd0cd0cd0cd0cd0cc0cc0cc0cc0cc0cc0cb0cb0cb0cb0cb0cb0cb0ca0ca0ca0ca0ca0ca0c90c90c90c90c90c90c90c80c80c80c80c80c80c70c70c70c70c70c70c60c60c60c60c60c60c60c50c50c50c50c50c50c40c40c40c40c40c40c40c30c30c30c30c30c30c20c20c20c20c20c20c20c10c10c10c10c10c10c00c00c00c00c00c00bf0bf0bf0bf0bf0bf0bf0be0be0be0be0be0be0bd0bd0bd0bd0bd0bd0bd0bc0bc0bc0bc0bc0bc0bb0bb0bb0bb0bb0bb0bb0ba0ba0ba0ba0ba0ba0b90b90b90b90b90b90b80b80b80b80b80b80b80b70b70b70b70b70b70b60b60b60b60b60b60b60b50b50b50b50b50b50b40b40b40b40b40b40b40b30b30b30b30b30b30b20b20b20b20b20b20b10b10b10b10b10b10b10b00b00b00b00b00b008708708708708708708705b05b05b05b05b05b02e02e02e02e02e02e02e0020020020020020020010010010010010010000000000000000000000af0af0af0af0af0af0ae0ae0ae0ae0ae0ae0ae0ad0ad0ad0ad0ad0ad0ac0ac0ac0ac0ac0ac0ac0ab0ab0ab0ab0ab0ab0aa0aa0aa0aa0aa0aa0a90a90a90a90a90a90a90a80a80a80a80a80a80a70a70a70a70a70a70a70a60a60a60a60a60a60a50a50a50a50a50a50a50a40a40a40a40a40a40a30a30a30a30a30a30a20a20a20a20a20a20a20a10a10a10a10a10a10a00a00a00a00a00a00a009f09f09f09f09f09f09e09e09e09e09e09e09e09d09d09d09d09d09d09c09c09c09c09c09c09b09b09b09b09b09b09b09a09a09a09a09a09a09909909909909909909909809809809809809809709709709709709709709609609609609609609509509509509509509409409409409409409409309309309309309309209209209209209209209109109109109109109009009009009009009008f08f08f08f08f08f08e08e08e08e08e08e08d08d08d08d08d08d08d08c08c08c08c08c08c08b08b08b08b08b08b08b08a08a08a08a08a08a08908908908908908908908808808808808808808708708708708708705b05b05b05b05b05b05b02e02e02e02e02e02e00200200200200200200200100100100100100100000000000000000000008608608608608608608508508508508508508408408408408408408408308308308308308308208208208208208208208108108108108108108008008008008008008007f07f07f07f07f07f07e07e07e07e07e07e07d07d07d07d07d07d07d07c07c07c07c07c07c07b07b07b07b07b07b07b07a07a07a07a07a07a07907907907907907907907807807807807807807707707707707707707607607607607607607607507507507507507507407407407407407407407307307307307307307207207207207207207207107107107107107107007007007007007006f06f06f06f06f06f06f06e06e06e06e06e06e06d06d06d06d06d06d06d06c06c06c06c06c06c06b06b06b06b06b06b06b06a06a06a06a06a06a06906906906906906906806806806806806806806706706706706706706606606606606606606606506506506506506506406406406406406406406306306306306306306206206206206206206106106106106106106106006006006006006005f05f05f05f05f05f05f05e05e05e05e05e05e05d05d05d05d05d05d05d05c05c05c05c05c05c05b05b05b05b05b05b02e02e02e02e02e02e02e00200200200200200200100100100100100100100000000000000000005a05a05a05a05a05a05a05905905905905905905805805805805805805705705705705705705705605605605605605605505505505505505505505405405405405405405305305305305305305305205205205205205205105105105105105105005005005005005005004f04f04f04f04f04f04e04e04e04e04e04e04e04d04d04d04d04d04d04c04c04c04c04c04c04c04b04b04b04b04b04b04a04a04a04a04a04a04904904904904904904904804804804804804804704704704704704704704604604604604604604504504504504504504504404404404404404404304304304304304304204204204204204204204104104104104104104004004004004004004003f03f03f03f03f03f03e03e03e03e03e03e03e03d03d03d03d03d03d03c03c03c03c03c03c03b03b03b03b03b03b03b03a03a03a03a03a03a03903903903903903903903803803803803803803703703703703703703703603603603603603603503503503503503503403403403403403403403303303303303303303203203203203203203203103103103103103103003003003003003003002f02f02f02f02f02f02e02e02e02e02e02e00200200200200200200200100100100100100100000000000000000000002d02d02d02d02d02d02c02c02c02c02c02c02c02b02b02b02b02b02b02a02a02a02a02a02a02902902902902902902902802802802802802802702702702702702702702602602602602602602502502502502502502502402402402402402402302302302302302302202202202202202202202102102102102102102002002002002002002001f01f01f01f01f01f01e01e01e01e01e01e01e01d01d01d01d01d01d01c01c01c01c01c01c01b01b01b01b01b01b01b01a01a01a01a01a01a01901901901901901901901801801801801801801701701701701701701701601601601601601601501501501501501501401401401401401401401301301301301301301201201201201201201201101101101101101101001001001001001001000f00f00f00f00f00f00e00e00e00e00e00e00d00d00d00d00d00d00d00c00c00c00c00c00c00b00b00b00b00b00b00b00a00a00a00a00a00a009009009009009009009008008008008008008007007007007007007006006006006006006006005005005005005005004004004004004004004003003003003003003002002002002002002002001001001001001001000000000000000000
theorem valid3_11 : checkProfile 8 {0,1,3} 277 data3_11 indices3_11 = true := by
  decide +kernel

def data3_12 : ℕ := 0x7e900000091800000000000000003f4800005eec01c7e9000000918000000540000002a3f4800155eec0237e900000130800000000000000003f4800005eec01e7e9000000918000000b40000005a3f48002d5eec0287e9000001308000000c4000000623f4800315eec0257e9000001c9800000000000000003f4800005eec0297e90000009180000012c000000963f48004b5eec02f7e9000001308000001b0000000d83f48006c5eec02b7e9000001c980000013c0000009e3f48004f5eec02c7e90000025e000000000000000003f4800005eec02e7e9000000918000001c0000000e03f4800705eec0367e9000001308000002c8000001643f4800b25eec0327e9000001c98000002bc0000015e3f4800af5eec0357e90000025e0000001e0000000f03f4800785eec0327e9000002e6000000000000000003f4800005eec0327e900000091800000270000001383f48009c5eec02c7e9000001308000004180000020c3f4801065eec02f7e9000001c9800000480000002403f4801205eec02c7e90000025e000000410000002083f4801045eec02e7e9000002e60000002980000014c3f4800a65eec02c7e900000358000000000000000003f4800005eec02c7e900000000000000000000000003f4800005eec1237e9000000918000003380000019c3f4800ce5eec0267e9000001308000005a0000002d03f4801685eec0287e9000001c98000006980000034c3f4801a65eec0267e90000025e0000006a8000003543f4801aa5eec0277e9000002e6000000590000002c83f4801645eec0267e900000358000000360000001b03f4800d85eec0267e9000003b1800000000000000003f4800005eec0277e9000000918000003f0000001f83f4800fc5eec0207e9000001308000007180000038c3f4801c65eec0217e9000001c98000008dc0000046e3f4802375eec0207e90000025e000000970000004b83f48025c5eec0207e9000002e60000008e0000004703f4802385eec0207e900000358000000708000003843f4801c25eec0207e9000003b1800000410000002083f4801045eec0207e900000130800000868000004343f48021a5eec01a7e9000001c9800000af40000057a3f4802bd5eec01a7e90000025e000000c4c000006263f4803135eec01a7e9000002e6000000c44000006223f4803115eec0197e900000358000000af0000005783f4802bc5eec01a7e9000003b1800000850000004283f4802145eec01a7e9000001c9800000cc8000006643f4803325eec0137e90000025e000000ee4000007723f4803b95eec0147e9000002e6000000fa0000007d03f4803e85eec0137e900000358000000ed40000076a3f4803b55eec0147e9000003b1800000cb80000065c3f48032e5eec0127e90000025e000001120000008903f4804485eec00d7e9000002e60000012a0000009503f4804a85eec00d7e9000003580000012940000094a3f4804a55eec00d7e9000003b1800001104000008823f4804415eec00d7e9000002e600000152c00000a963f48054b5eec0077e9000003580000015e000000af03f4805785eec0067e9000003b180000151400000a8a3f4805455eec006
def indices3_12 : ℕ := 0x2002002002002002002002002002002002002003503503503503503503502002002002002002003403403403403403403403303303303303303302002002002002002003203203203203203203203103103103103103103003003003003003003002002002002002002002f02f02f02f02f02f02f02e02e02e02e02e02e02d02d02d02d02d02d02c02c02c02c02c02c02c02002002002002002002b02b02b02b02b02b02b02a02a02a02a02a02a02902902902902902902902802802802802802802702702702702702702002002002002002002002002002002002002003503503503503503503502002002002002002003403403403403403403403303303303303303302002002002002002003203203203203203203203103103103103103103003003003003003003002002002002002002002f02f02f02f02f02f02f02e02e02e02e02e02e02d02d02d02d02d02d02c02c02c02c02c02c02c02002002002002002002b02b02b02b02b02b02b02a02a02a02a02a02a02902902902902902902902802802802802802802702702702702702702002002002002002002002602602602602602602502502502502502502502402402402402402402302302302302302302302202202202202202202102102102102102102002002002002002002002002002002002002003503503503503503503502002002002002002003403403403403403403403303303303303303302002002002002002003203203203203203203203103103103103103103003003003003003003002002002002002002002f02f02f02f02f02f02f02e02e02e02e02e02e02d02d02d02d02d02d02c02c02c02c02c02c02c02002002002002002002b02b02b02b02b02b02b02a02a02a02a02a02a02902902902902902902902802802802802802802702702702702702702002002002002002002002602602602602602602502502502502502502502402402402402402402302302302302302302302202202202202202202102102102102102102002002002002002002001f01f01f01f01f01f01e01e01e01e01e01e01e01d01d01d01d01d01d01c01c01c01c01c01c01c01b01b01b01b01b01b01a01a01a01a01a01a01901901901901901901902002002002002002003503503503503503503502002002002002002003403403403403403403403303303303303303302002002002002002003203203203203203203203103103103103103103003003003003003003002002002002002002002f02f02f02f02f02f02f02e02e02e02e02e02e02d02d02d02d02d02d02c02c02c02c02c02c02c02002002002002002002b02b02b02b02b02b02b02a02a02a02a02a02a02902902902902902902902802802802802802802702702702702702702002002002002002002002602602602602602602502502502502502502502402402402402402402302302302302302302302202202202202202202102102102102102102002002002002002002001f01f01f01f01f01f01e01e01e01e01e01e01e01d01d01d01d01d01d01c01c01c01c01c01c01c01b01b01b01b01b01b01a01a01a01a01a01a01901901901901901901901801801801801801801701701701701701701701601601601601601601501501501501501501501401401401401401401301301301301301301201201201201201201202002002002002002003403403403403403403403303303303303303302002002002002002002003203203203203203203103103103103103103003003003003003003002002002002002002002f02f02f02f02f02f02f02e02e02e02e02e02e02d02d02d02d02d02d02d02c02c02c02c02c02c02002002002002002002b02b02b02b02b02b02b02a02a02a02a02a02a02902902902902902902902802802802802802802702702702702702702702002002002002002002602602602602602602502502502502502502502402402402402402402302302302302302302302202202202202202202102102102102102102102002002002002002001f01f01f01f01f01f01e01e01e01e01e01e01e01d01d01d01d01d01d01c01c01c01c01c01c01c01b01b01b01b01b01b01a01a01a01a01a01a01a01901901901901901901801801801801801801701701701701701701701601601601601601601501501501501501501501401401401401401401301301301301301301301201201201201201201101101101101101101001001001001001001000f00f00f00f00f00f00e00e00e00e00e00e00e00d00d00d00d00d00d00c00c00c00c00c00c00c02002002002002002003203203203203203203103103103103103103103003003003003003002002002002002002002002f02f02f02f02f02f02e02e02e02e02e02e02e02d02d02d02d02d02d02c02c02c02c02c02c02002002002002002002002b02b02b02b02b02b02a02a02a02a02a02a02a02902902902902902902802802802802802802802702702702702702702002002002002002002602602602602602602602502502502502502502402402402402402402402302302302302302302202202202202202202202102102102102102102002002002002002001f01f01f01f01f01f01f01e01e01e01e01e01e01d01d01d01d01d01d01d01c01c01c01c01c01c01b01b01b01b01b01b01b01a01a01a01a01a01a01901901901901901901801801801801801801801701701701701701701601601601601601601601501501501501501501401401401401401401401301301301301301301201201201201201201101101101101101101101001001001001001000f00f00f00f00f00f00f00e00e00e00e00e00e00d00d00d00d00d00d00d00c00c00c00c00c00c00b00b00b00b00b00b00a00a00a00a00a00a00a00900900900900900900800800800800800800800700700700700700702002002002002002002002f02f02f02f02f02f02e02e02e02e02e02e02d02d02d02d02d02d02d02c02c02c02c02c02c02002002002002002002002b02b02b02b02b02b02a02a02a02a02a02a02a02902902902902902902802802802802802802702702702702702702702002002002002002002602602602602602602602502502502502502502402402402402402402402302302302302302302202202202202202202102102102102102102102002002002002002001f01f01f01f01f01f01f01e01e01e01e01e01e01d01d01d01d01d01d01d01c01c01c01c01c01c01b01b01b01b01b01b01a01a01a01a01a01a01a01901901901901901901801801801801801801801701701701701701701601601601601601601601501501501501501501401401401401401401301301301301301301301201201201201201201101101101101101101101001001001001001000f00f00f00f00f00f00f00e00e00e00e00e00e00d00d00d00d00d00d00c00c00c00c00c00c00c00b00b00b00b00b00b00a00a00a00a00a00a00a00900900900900900900800800800800800800800700700700700700700600600600600600600500500500500500500500400400400400400400300300300300300300302002002002002002002b02b02b02b02b02b02b02a02a02a02a02a02a02902902902902902902802802802802802802802702702702702702702002002002002002002002602602602602602602502502502502502502502402402402402402402302302302302302302202202202202202202202102102102102102102002002002002002002001f01f01f01f01f01f01e01e01e01e01e01e01e01d01d01d01d01d01d01c01c01c01c01c01c01b01b01b01b01b01b01b01a01a01a01a01a01a01901901901901901901901801801801801801801701701701701701701701601601601601601601501501501501501501401401401401401401401301301301301301301201201201201201201201101101101101101101001001001001001001000f00f00f00f00f00f00e00e00e00e00e00e00d00d00d00d00d00d00d00c00c00c00c00c00c00b00b00b00b00b00b00b00a00a00a00a00a00a009009009009009009009008008008008008008007007007007007007006006006006006006006005005005005005005004004004004004004004003003003003003003002002002002002002002001001001001001001000000000000000000
theorem valid3_12 : checkProfile 8 {2,3} 54 data3_12 indices3_12 = true := by
  decide +kernel

def data3_13 : ℕ := 0x7e900000091800000000000000003f4800001d880077e9000000918000000540000002a3f48000e1d880077e900000130800000000000000003f4800001d880067e9000000918000000b40000005a3f4800201d880077e9000001308000000c4000000623f4800231d880067e9000001c9800000000000000003f4800001d880077e90000009180000012c000000963f4800381d880077e9000001308000001b0000000d83f4800511d880067e9000001c980000013c0000009e3f48003b1d880067e90000025e000000000000000003f4800001d880077e900000000000000000000000003f4800001d880257e9000000918000001c0000000e03f4800571d880077e9000001308000002c8000001643f48008a1d880067e9000001c98000002bc0000015e3f4800881d880077e90000025e0000001e0000000f03f48005d1d880067e9000002e6000000000000000003f4800001d880067e900000091800000000000000003f4800001ab80077e9000000918000000540000002a3f4800071ab80077e900000130800000000000000003f4800001ab80067e9000000918000000b40000005a3f4800131ab80077e9000001308000000c4000000623f4800151ab80067e9000001c9800000000000000003f4800001ab80077e90000009180000012c000000963f4800251ab80077e9000001308000001b0000000d83f4800361ab80067e9000001c980000013c0000009e3f4800271ab80067e90000025e000000000000000003f4800001ab80077e9000000918000001c0000000e03f48003e1ab80077e9000001308000002c8000001643f4800621ab80067e9000001c98000002bc0000015e3f4800611ab80077e90000025e0000001e0000000f03f4800421ab80067e9000002e6000000000000000003f4800001ab80067e900000000000000000000000003f4800001ab802c7e900000091800000270000001383f48005e1ab80067e9000001308000004180000020c3f48009c1ab80077e9000001c9800000480000002403f4800ac1ab80067e90000025e000000410000002083f48009c1ab80077e9000002e60000002980000014c3f4800621ab80067e900000358000000000000000003f4800001ab80067e900000091800000000000000003f48000017180077e9000000918000000540000002a3f48000017180077e900000130800000000000000003f48000017180067e9000000918000000b40000005a3f48000617180077e9000001308000000c4000000623f48000717180067e9000001c9800000000000000003f48000017180077e90000009180000012c000000963f48001217180077e9000001308000001b0000000d83f48001b17180067e9000001c980000013c0000009e3f48001317180067e90000025e000000000000000003f48000017180077e9000000918000001c0000000e03f48002517180077e9000001308000002c8000001643f48003a17180067e9000001c98000002bc0000015e3f48003a17180077e90000025e0000001e0000000f03f48002717180067e9000002e6000000000000000003f48000017180067e900000091800000270000001383f48003f17180067e9000001308000004180000020c3f48006717180077e9000001c9800000480000002403f48007217180067e90000025e000000410000002083f48006817180077e9000002e60000002980000014c3f48004017180067e900000358000000000000000003f48000017180067e900000000000000000000000003f48000017180337e9000000918000003380000019c3f48005f17180067e9000001308000005a0000002d03f4800a217180077e9000001c98000006980000034c3f4800bf17180067e90000025e0000006a8000003543f4800c017180077e9000002e6000000590000002c83f4800a117180067e900000358000000360000001b03f48006017180067e9000003b1800000000000000003f48000017180077e900000091800000000000000003f48000012e00077e9000000918000000540000002a3f48000012e00077e900000130800000000000000003f48000012e00067e9000000918000000b40000005a3f48000012e00077e9000001308000000c4000000623f48000012e00067e9000001c9800000000000000003f48000012e00077e90000009180000012c000000963f48000612e00077e9000001308000001b0000000d83f48000712e00067e9000001c980000013c0000009e3f48000612e00067e90000025e000000000000000003f48000012e00077e9000000918000001c0000000e03f48001312e00077e9000001308000002c8000001643f48001912e00067e9000001c98000002bc0000015e3f48001a12e00077e90000025e0000001e0000000f03f48001312e00067e9000002e6000000000000000003f48000012e00067e900000091800000270000001383f48002712e00067e9000001308000004180000020c3f48003912e00077e9000001c9800000480000002403f48003f12e00067e90000025e000000410000002083f48003b12e00077e9000002e60000002980000014c3f48002512e00067e900000358000000000000000003f48000012e00067e900000000000000000000000003f48000012e002c7e9000000918000003380000019c3f48004112e00067e9000001308000005a0000002d03f48006712e00077e9000001c98000006980000034c3f48007912e00067e90000025e0000006a8000003543f48007912e00077e9000002e6000000590000002c83f48006712e00067e900000358000000360000001b03f48003f12e00067e9000003b1800000000000000003f48000012e00077e9000000918000003f0000001f83f48005a12e00067e9000001308000007180000038c3f48009b12e00077e9000001c98000008dc0000046e3f4800c112e00067e90000025e000000970000004b83f4800cd12e00077e9000002e60000008e0000004703f4800be12e00067e900000358000000708000003843f48009b12e00067e9000003b1800000410000002083f48005912e00077e9000000918000000540000002a3f4800000e400077e900000130800000000000000003f4800000e400067e9000000918000000b40000005a3f4800000e400067e9000001308000000c4000000623f4800000e400067e9000001c9800000000000000003f4800000e400077e90000009180000012c000000963f4800000e400077e9000001308000001b0000000d83f4800000e400067e9000001c980000013c0000009e3f4800000e400077e90000025e000000000000000003f4800000e400067e9000000918000001c0000000e03f4800060e400077e9000001308000002c8000001643f4800060e400067e9000001c98000002bc0000015e3f4800070e400077e90000025e0000001e0000000f03f4800060e400067e9000002e6000000000000000003f4800000e400077e900000091800000270000001383f4800140e400067e9000001308000004180000020c3f4800180e400077e9000001c9800000480000002403f48001a0e400067e90000025e000000410000002083f48001a0e400077e9000002e60000002980000014c3f4800120e400067e900000358000000000000000003f4800000e400077e900000000000000000000000003f4800000e400257e9000000918000003380000019c3f4800280e400067e9000001308000005a0000002d03f4800390e400077e9000001c98000006980000034c3f4800400e400067e90000025e0000006a8000003543f48003f0e400077e9000002e6000000590000002c83f48003a0e400067e900000358000000360000001b03f4800250e400077e9000003b1800000000000000003f4800000e400067e9000000918000003f0000001f83f48003b0e400067e9000001308000007180000038c3f4800610e400077e9000001c98000008dc0000046e3f4800740e400067e90000025e000000970000004b83f4800790e400077e9000002e60000008e0000004703f4800710e400067e900000358000000708000003843f4800610e400077e9000003b1800000410000002083f4800380e400067e900000130800000868000004343f4800880e400067e9000001c9800000af40000057a3f4800af0e400077e90000025e000000c4c000006263f4800c10e400067e9000002e6000000c44000006223f4800bd0e400077e900000358000000af0000005783f4800ac0e400067e9000003b1800000850000004283f4800870e400077e9000000918000000b40000005a3f48000009700067e9000001308000000c4000000623f48000009700077e9000001c9800000000000000003f48000009700067e90000009180000012c000000963f48000009700067e9000001308000001b0000000d83f48000009700077e9000001c980000013c0000009e3f48000009700067e90000025e000000000000000003f48000009700067e9000000918000001c0000000e03f48000009700067e9000001308000002c8000001643f48000009700077e9000001c98000002bc0000015e3f48000009700067e90000025e0000001e0000000f03f48000009700077e9000002e6000000000000000003f48000009700067e900000091800000270000001383f48000709700077e9000001308000004180000020c3f48000609700067e9000001c9800000480000002403f48000609700077e90000025e000000410000002083f48000709700067e9000002e60000002980000014c3f48000609700077e900000358000000000000000003f48000009700067e900000000000000000000000003f48000009700207e9000000918000003380000019c3f48001409700077e9000001308000005a0000002d03f48001a09700067e9000001c98000006980000034c3f48001909700077e90000025e0000006a8000003543f48001909700067e9000002e6000000590000002c83f48001a09700077e900000358000000360000001b03f48001309700067e9000003b1800000000000000003f48000009700067e9000000918000003f0000001f83f48002109700077e9000001308000007180000038c3f48003409700067e9000001c98000008dc0000046e3f48003a09700077e90000025e000000970000004b83f48003909700067e9000002e60000008e0000004703f48003809700077e900000358000000708000003843f48003409700067e9000003b1800000410000002083f48002009700067e900000130800000868000004343f48004e09700077e9000001c9800000af40000057a3f48006109700067e90000025e000000c4c000006263f48006709700077e9000002e6000000c44000006223f48006409700067e900000358000000af0000005783f48005f09700077e9000003b1800000850000004283f48004e09700067e9000001c9800000cc8000006643f48008809700067e90000025e000000ee4000007723f48009b09700077e9000002e6000000fa0000007d03f48009e09700067e900000358000000ed40000076a3f48009809700077e9000003b1800000cb80000065c3f48008609700067e90000009180000012c000000963f480000049c0067e9000001308000001b0000000d83f480000049c0067e9000001c980000013c0000009e3f480000049c0077e90000025e000000000000000003f480000049c0067e9000000918000001c0000000e03f480000049c0067e9000001308000002c8000001643f480000049c0077e9000001c98000002bc0000015e3f480000049c0067e90000025e0000001e0000000f03f480000049c0067e9000002e6000000000000000003f480000049c0077e900000091800000270000001383f480000049c0077e9000001308000004180000020c3f480000049c0067e9000001c9800000480000002403f480000049c0077e90000025e000000410000002083f480000049c0067e9000002e60000002980000014c3f480000049c0067e900000358000000000000000003f480000049c0077e900000000000000000000000003f480000049c01a7e9000000918000003380000019c3f480006049c0077e9000001308000005a0000002d03f480007049c0067e9000001c98000006980000034c3f480006049c0077e90000025e0000006a8000003543f480006049c0067e9000002e6000000590000002c83f480007049c0067e900000358000000360000001b03f480006049c0077e9000003b1800000000000000003f480000049c0067e9000000918000003f0000001f83f48000d049c0077e9000001308000007180000038c3f480013049c0067e9000001c98000008dc0000046e3f480014049c0077e90000025e000000970000004b83f480012049c0067e9000002e60000008e0000004703f480013049c0067e900000358000000708000003843f480014049c0077e9000003b1800000410000002083f48000c049c0067e900000130800000868000004343f480020049c0077e9000001c9800000af40000057a3f480027049c0067e90000025e000000c4c000006263f480026049c0077e9000002e6000000c44000006223f480025049c0067e900000358000000af0000005783f480027049c0067e9000003b1800000850000004283f480020049c0077e9000001c9800000cc8000006643f48003b049c0067e90000025e000000ee4000007723f48003f049c0077e9000002e6000000fa0000007d03f48003f049c0067e900000358000000ed40000076a3f480040049c0077e9000003b1800000cb80000065c3f480039049c0067e90000025e000001120000008903f48005a049c0067e9000002e60000012a0000009503f48005e049c0077e9000003580000012940000094a3f480060049c0067e9000003b1800001104000008823f480059049c0077e9000000918000001c0000000e03f48000000000077e9000001308000002c8000001643f48000000000067e9000001c98000002bc0000015e3f48000000000067e90000025e0000001e0000000f03f48000000000077e9000002e6000000000000000003f48000000000067e900000091800000270000001383f48000000000067e9000001308000004180000020c3f48000000000077e9000001c9800000480000002403f48000000000067e90000025e000000410000002083f48000000000067e9000002e60000002980000014c3f48000000000077e900000358000000000000000003f48000000000067e900000000000000000000000003f48000000000147e9000000918000003380000019c3f48000000000067e9000001308000005a0000002d03f48000000000077e9000001c98000006980000034c3f48000000000067e90000025e0000006a8000003543f48000000000067e9000002e6000000590000002c83f48000000000077e900000358000000360000001b03f48000000000067e9000003b1800000000000000003f48000000000077e9000000918000003f0000001f83f48000000000067e9000001308000007180000038c3f48000000000077e9000001c98000008dc0000046e3f48000000000067e90000025e000000970000004b83f48000000000067e9000002e60000008e0000004703f48000000000077e900000358000000708000003843f48000000000067e9000003b1800000410000002083f48000000000077e900000130800000868000004343f48000000000067e9000001c9800000af40000057a3f48000000000077e90000025e000000c4c000006263f48000000000067e9000002e6000000c44000006223f48000000000067e900000358000000af0000005783f48000000000077e9000003b1800000850000004283f48000000000067e9000001c9800000cc8000006643f48000000000077e90000025e000000ee4000007723f48000000000067e9000002e6000000fa0000007d03f48000000000077e900000358000000ed40000076a3f48000000000067e9000003b1800000cb80000065c3f48000000000067e90000025e000001120000008903f48000000000077e9000002e60000012a0000009503f48000000000067e9000003580000012940000094a3f48000000000077e9000003b1800001104000008823f48000000000067e9000002e600000152c00000a963f48000000000077e9000003580000015e000000af03f48000000000067e9000003b180000151400000a8a3f4800000000006
def indices3_13 : ℕ := 0x10a10a10a10a10a10a10a10a10a10a10a10a10a11411411411411411411410a10a10a10a10a10a11311311311311311311311211211211211211210a10a10a10a10a10a11111111111111111111111011011011011011010f10f10f10f10f10f10f10a10a10a10a10a10a10e10e10e10e10e10e10e10d10d10d10d10d10d10c10c10c10c10c10c10b10b10b10b10b10b10b10a10a10a10a10a10a1091091091091091091091081081081081081081071071071071071071071061061061061061061051051051051051050f50f50f50f50f50f50f50f50f50f50f50f50f51041041041041041041040f50f50f50f50f50f51031031031031031031031021021021021021020f50f50f50f50f50f51011011011011011011011001001001001001000ff0ff0ff0ff0ff0ff0ff0f50f50f50f50f50f50fe0fe0fe0fe0fe0fe0fe0fd0fd0fd0fd0fd0fd0fc0fc0fc0fc0fc0fc0fb0fb0fb0fb0fb0fb0fb0f50f50f50f50f50f50fa0fa0fa0fa0fa0fa0fa0f90f90f90f90f90f90f80f80f80f80f80f80f80f70f70f70f70f70f70f60f60f60f60f60f60f50f50f50f50f50f50f50f40f40f40f40f40f40f30f30f30f30f30f30f30f20f20f20f20f20f20f10f10f10f10f10f10f10f00f00f00f00f00f00ef0ef0ef0ef0ef0ef0d90d90d90d90d90d90d90d90d90d90d90d90d90ee0ee0ee0ee0ee0ee0ee0d90d90d90d90d90d90ed0ed0ed0ed0ed0ed0ed0ec0ec0ec0ec0ec0ec0d90d90d90d90d90d90eb0eb0eb0eb0eb0eb0eb0ea0ea0ea0ea0ea0ea0e90e90e90e90e90e90e90d90d90d90d90d90d90e80e80e80e80e80e80e80e70e70e70e70e70e70e60e60e60e60e60e60e50e50e50e50e50e50e50d90d90d90d90d90d90e40e40e40e40e40e40e40e30e30e30e30e30e30e20e20e20e20e20e20e20e10e10e10e10e10e10e00e00e00e00e00e00d90d90d90d90d90d90d90df0df0df0df0df0df0de0de0de0de0de0de0de0dd0dd0dd0dd0dd0dd0dc0dc0dc0dc0dc0dc0dc0db0db0db0db0db0db0da0da0da0da0da0da0d90d90d90d90d90d90d90d80d80d80d80d80d80d70d70d70d70d70d70d70d60d60d60d60d60d60d50d50d50d50d50d50d50d40d40d40d40d40d40d30d30d30d30d30d30d20d20d20d20d20d20d20bc0bc0bc0bc0bc0bc0d10d10d10d10d10d10d10bc0bc0bc0bc0bc0bc0d00d00d00d00d00d00d00cf0cf0cf0cf0cf0cf0bc0bc0bc0bc0bc0bc0ce0ce0ce0ce0ce0ce0ce0cd0cd0cd0cd0cd0cd0cc0cc0cc0cc0cc0cc0cc0bc0bc0bc0bc0bc0bc0cb0cb0cb0cb0cb0cb0cb0ca0ca0ca0ca0ca0ca0c90c90c90c90c90c90c80c80c80c80c80c80c80bc0bc0bc0bc0bc0bc0c70c70c70c70c70c70c70c60c60c60c60c60c60c50c50c50c50c50c50c50c40c40c40c40c40c40c30c30c30c30c30c30bc0bc0bc0bc0bc0bc0bc0c20c20c20c20c20c20c10c10c10c10c10c10c10c00c00c00c00c00c00bf0bf0bf0bf0bf0bf0bf0be0be0be0be0be0be0bd0bd0bd0bd0bd0bd0bc0bc0bc0bc0bc0bc0bc0bb0bb0bb0bb0bb0bb0ba0ba0ba0ba0ba0ba0ba0b90b90b90b90b90b90b80b80b80b80b80b80b80b70b70b70b70b70b70b60b60b60b60b60b60b50b50b50b50b50b50b50b40b40b40b40b40b40b30b30b30b30b30b30b30b20b20b20b20b20b20b10b10b10b10b10b10b10b00b00b00b00b00b00af0af0af0af0af0af0ae0ae0ae0ae0ae0ae0ae0990990990990990990ad0ad0ad0ad0ad0ad0ad0ac0ac0ac0ac0ac0ac0990990990990990990990ab0ab0ab0ab0ab0ab0aa0aa0aa0aa0aa0aa0a90a90a90a90a90a90a90990990990990990990a80a80a80a80a80a80a80a70a70a70a70a70a70a60a60a60a60a60a60a60a50a50a50a50a50a50990990990990990990a40a40a40a40a40a40a40a30a30a30a30a30a30a20a20a20a20a20a20a20a10a10a10a10a10a10a00a00a00a00a00a00a009909909909909909909f09f09f09f09f09f09e09e09e09e09e09e09e09d09d09d09d09d09d09c09c09c09c09c09c09c09b09b09b09b09b09b09a09a09a09a09a09a09a09909909909909909909809809809809809809709709709709709709709609609609609609609509509509509509509509409409409409409409309309309309309309309209209209209209209109109109109109109009009009009009009008f08f08f08f08f08f08e08e08e08e08e08e08e08d08d08d08d08d08d08c08c08c08c08c08c08c08b08b08b08b08b08b08a08a08a08a08a08a08908908908908908908908808808808808808808708708708708708708708608608608608608608508508508508508508507207207207207207208408408408408408408308308308308308308308208208208208208207207207207207207207208108108108108108108008008008008008008007f07f07f07f07f07f07e07e07e07e07e07e07207207207207207207207d07d07d07d07d07d07c07c07c07c07c07c07c07b07b07b07b07b07b07a07a07a07a07a07a07a07907907907907907907207207207207207207807807807807807807807707707707707707707607607607607607607607507507507507507507407407407407407407407307307307307307307207207207207207207107107107107107107107007007007007007006f06f06f06f06f06f06f06e06e06e06e06e06e06d06d06d06d06d06d06d06c06c06c06c06c06c06b06b06b06b06b06b06a06a06a06a06a06a06a06906906906906906906806806806806806806806706706706706706706606606606606606606606506506506506506506406406406406406406306306306306306306306206206206206206206106106106106106106106006006006006006005f05f05f05f05f05f05f05e05e05e05e05e05e05d05d05d05d05d05d05c05c05c05c05c05c05c05b05b05b05b05b05b05a05a05a05a05a05a05a05905905905905905904904904904904904904905805805805805805805705705705705705705605605605605605605605505505505505505504904904904904904904905405405405405405405305305305305305305305205205205205205205105105105105105105005005005005005005004904904904904904904f04f04f04f04f04f04f04e04e04e04e04e04e04d04d04d04d04d04d04d04c04c04c04c04c04c04b04b04b04b04b04b04a04a04a04a04a04a04a04904904904904904904804804804804804804804704704704704704704604604604604604604604504504504504504504404404404404404404304304304304304304304204204204204204204104104104104104104104004004004004004003f03f03f03f03f03f03f03e03e03e03e03e03e03d03d03d03d03d03d03c03c03c03c03c03c03c03b03b03b03b03b03b03a03a03a03a03a03a03a03903903903903903903803803803803803803803703703703703703703603603603603603603503503503503503503503403403403403403403303303303303303303303203203203203203203103103103103103103103003003003003003002f02f02f02f02f02f02e02e02e02e02e02e02e02d02d02d02d02d02d02c02c02c02c02c02c02c02002002002002002002b02b02b02b02b02b02b02a02a02a02a02a02a02902902902902902902802802802802802802802702702702702702702002002002002002002002602602602602602602502502502502502502502402402402402402402302302302302302302202202202202202202202102102102102102102002002002002002002001f01f01f01f01f01f01e01e01e01e01e01e01e01d01d01d01d01d01d01c01c01c01c01c01c01b01b01b01b01b01b01b01a01a01a01a01a01a01901901901901901901901801801801801801801701701701701701701701601601601601601601501501501501501501401401401401401401401301301301301301301201201201201201201201101101101101101101001001001001001001000f00f00f00f00f00f00e00e00e00e00e00e00d00d00d00d00d00d00d00c00c00c00c00c00c00b00b00b00b00b00b00b00a00a00a00a00a00a009009009009009009009008008008008008008007007007007007007006006006006006006006005005005005005005004004004004004004004003003003003003003002002002002002002002001001001001001001000000000000000000
theorem valid3_13 : checkProfile 8 {0,2,3} 277 data3_13 indices3_13 = true := by
  decide +kernel

def data3_14 : ℕ := 0x7e90000009180000005400000000000000003f480157e9000000918000000b400000000000000003f480157e9000001308000000c400000000000000003f480127e90000009180000012c00000000000000003f480157e9000001308000001b000000000000000003f480127e9000001c980000013c00000000000000003f480127e9000000918000001c000000000000000003f480157e9000001308000002c800000000000000003f480127e9000001c98000002bc00000000000000003f480157e90000025e0000001e000000000000000003f480127e90000009180000027000000000000000003f4800c7e90000013080000041800000000000000003f4800e7e9000001c980000048000000000000000003f4800c7e90000025e00000041000000000000000003f4800e7e9000002e600000029800000000000000003f4800c7e90000009180000033800000000000000003f480067e9000001308000005a000000000000000003f480077e9000001c980000069800000000000000003f480067e90000025e0000006a800000000000000003f480077e9000002e600000059000000000000000003f480067e90000035800000036000000000000000003f480067e90000009180000000000000000000000003f4801c7e9000000918000000540000000e000000073f480077e9000000918000000b40000000c000000063f480077e9000001308000000c40000000e000000073f480067e90000009180000012c0000000c000000063f480077e9000001308000001b00000000e000000073f480067e9000001c980000013c0000000c000000063f480067e9000000918000001c00000000c000000063f480077e9000001308000002c80000000e000000073f480067e9000001c98000002bc0000000c000000063f480077e90000025e0000001e00000000e000000073f480067e9000000918000002700000000c000000063f480067e9000001308000004180000000e000000073f480077e9000001c98000004800000000c000000063f480067e90000025e0000004100000000c000000063f480077e9000002e60000002980000000e000000073f480067e9000000918000003380000000c000000063f480067e9000001308000005a00000000e000000073f480077e9000001c98000006980000000c000000063f480067e90000025e0000006a80000000e000000073f480077e9000002e60000005900000000c000000063f480067e9000003580000003600000000c000000063f480067e9000000918000003f000000000000000003f480067e90000013080000071800000000000000003f480077e9000001c98000008dc00000000000000003f480067e90000025e00000097000000000000000003f480077e9000002e60000008e000000000000000003f480067e90000035800000070800000000000000003f480067e9000003b180000041000000000000000003f480077e9000000918000000540000001c0000000e3f480077e90000013080000000000000000000000003f4801e7e9000000918000000b400000026000000133f480067e9000001308000000c40000002a000000153f480067e90000009180000012c00000024000000123f480077e9000001308000001b0000000360000001b3f480067e9000001c980000013c00000026000000133f480077e9000000918000001c000000024000000123f480077e9000001308000002c8000000360000001b3f480067e9000001c98000002bc00000032000000193f480077e90000025e0000001e000000028000000143f480067e90000009180000027000000024000000123f480067e900000130800000418000000360000001b3f480077e9000001c980000048000000032000000193f480067e90000025e00000041000000032000000193f480077e9000002e60000002980000002a000000153f480067e90000009180000033800000024000000123f480067e9000001308000005a0000000360000001b3f480077e9000001c980000069800000032000000193f480067e90000025e0000006a8000000340000001a3f480077e9000002e600000059000000032000000193f480067e90000035800000036000000026000000133f480077e9000000918000003f00000001a0000000d3f480067e90000013080000071800000026000000133f480077e9000001c98000008dc00000028000000143f480067e90000025e00000097000000026000000133f480077e9000002e60000008e000000028000000143f480067e90000035800000070800000024000000123f480077e9000003b1800000410000000180000000c3f480067e90000013080000086800000000000000003f480067e9000001c9800000af400000000000000003f480077e90000025e000000c4c00000000000000003f480067e9000002e6000000c4400000000000000003f480077e900000358000000af000000000000000003f480067e9000003b180000085000000000000000003f480077e9000000918000000b400000040000000203f480067e9000001308000000c400000046000000233f480077e9000001c980000000000000000000000003f480297e90000009180000012c0000004a000000253f480067e9000001308000001b00000006c000000363f480077e9000001c980000013c0000004e000000273f480067e9000000918000001c000000048000000243f480067e9000001308000002c8000000780000003c3f480077e9000001c98000002bc00000072000000393f480067e90000025e0000001e000000050000000283f480077e90000009180000027000000048000000243f480077e900000130800000418000000780000003c3f480067e9000001c98000004800000007e0000003f3f480077e90000025e00000041000000072000000393f480067e9000002e600000029800000052000000293f480077e90000009180000033800000048000000243f480077e9000001308000005a0000000780000003c3f480067e9000001c98000006980000007e0000003f3f480077e90000025e0000006a800000082000000413f480067e9000002e600000059000000072000000393f480077e9000003580000003600000004e000000273f480067e9000000918000003f000000040000000203f480077e90000013080000071800000066000000333f480067e9000001c98000008dc000000760000003b3f480077e90000025e00000097000000072000000393f480067e9000002e60000008e0000000760000003b3f480077e90000035800000070800000062000000313f480067e9000003b18000004100000003e0000001f3f480067e90000013080000086800000040000000203f480077e9000001c9800000af40000004e000000273f480067e90000025e000000c4c0000004e000000273f480077e9000002e6000000c440000004e000000273f480067e900000358000000af00000004c000000263f480077e9000003b18000008500000003c0000001e3f480067e9000001c9800000cc800000000000000003f480067e90000025e000000ee400000000000000003f480077e9000002e6000000fa000000000000000003f480067e900000358000000ed400000000000000003f480077e9000003b1800000cb800000000000000003f480067e90000009180000012c00000070000000383f480067e9000001308000001b0000000a2000000513f480067e9000001c980000013c000000760000003b3f480077e90000025e00000000000000000000000003f4802e7e9000000918000001c00000007a0000003d3f480067e9000001308000002c8000000c8000000643f480077e9000001c98000002bc000000c0000000603f480067e90000025e0000001e000000086000000433f480067e900000091800000270000000780000003c3f480077e900000130800000418000000d40000006a3f480067e9000001c9800000480000000e4000000723f480077e90000025e000000410000000cc000000663f480067e9000002e600000029800000088000000443f480067e900000091800000338000000780000003c3f480077e9000001308000005a0000000d40000006a3f480067e9000001c9800000698000000f0000000783f480077e90000025e0000006a8000000f60000007b3f480067e9000002e6000000590000000cc000000663f480067e90000035800000036000000082000000413f480077e9000000918000003f000000072000000393f480077e900000130800000718000000c0000000603f480067e9000001c98000008dc000000ea000000753f480077e90000025e000000970000000f2000000793f480067e9000002e60000008e0000000ec000000763f480067e900000358000000708000000ba0000005d3f480077e9000003b180000041000000072000000393f480067e9000001308000008680000009a0000004d3f480077e9000001c9800000af4000000c2000000613f480067e90000025e000000c4c000000ce000000673f480077e9000002e6000000c44000000d0000000683f480067e900000358000000af0000000be0000005f3f480067e9000003b180000085000000092000000493f480077e9000001c9800000cc8000000760000003b3f480067e90000025e000000ee400000080000000403f480077e9000002e6000000fa000000084000000423f480067e900000358000000ed40000007e0000003f3f480077e9000003b1800000cb800000070000000383f480067e90000025e00000112000000000000000003f480067e9000002e60000012a000000000000000003f480077e90000035800000129400000000000000003f480067e9000003b180000110400000000000000003f480077e9000000918000001c0000000ae000000573f480077e9000001308000002c8000001160000008b3f480067e9000001c98000002bc0000010e000000873f480067e90000025e0000001e0000000bc0000005e3f480077e9000002e600000000000000000000000003f480327e900000091800000270000000b60000005b3f480067e9000001308000004180000013e0000009f3f480077e9000001c980000048000000158000000ac3f480067e90000025e000000410000001360000009b3f480067e9000002e6000000298000000ca000000653f480077e90000035800000000000000000000000003f4802c7e90000000000000000000000000000000003f481237e900000091800000338000000b40000005a3f480067e9000001308000005a00000014a000000a53f480077e9000001c98000006980000017c000000be3f480067e90000025e0000006a800000184000000c23f480067e9000002e600000059000000140000000a03f480077e900000358000000360000000c6000000633f480067e9000003b180000000000000000000000003f480277e9000000918000003f0000000ae000000573f480067e900000130800000718000001340000009a3f480077e9000001c98000008dc00000184000000c23f480067e90000025e00000097000000198000000cc3f480067e9000002e60000008e000000188000000c43f480077e9000003580000007080000012c000000963f480067e9000003b1800000410000000b40000005a3f480077e9000001308000008680000010e000000873f480067e9000001c9800000af40000015c000000ae3f480077e90000025e000000c4c00000182000000c13f480067e9000002e6000000c4400000186000000c33f480067e900000358000000af000000158000000ac3f480077e9000003b180000085000000104000000823f480067e9000001c9800000cc800000112000000893f480077e90000025e000000ee400000132000000993f480067e9000002e6000000fa000000148000000a43f480077e900000358000000ed400000130000000983f480067e9000003b1800000cb800000108000000843f480067e90000025e000001120000000b60000005b3f480077e9000002e60000012a0000000c2000000613f480067e900000358000001294000000c2000000613f480077e9000003b1800001104000000ae000000573f480067e9000002e600000152c00000000000000003f480077e9000003580000015e000000000000000003f480067e9000003b180000151400000000000000003f48006
def indices3_14 : ℕ := 0x200200200200200200200200200200200200200bb0bb0bb0bb0bb0bb0bb0200200200200200200d00d00d00d00d00d00d009d09d09d09d09d09d0200200200200200200cf0cf0cf0cf0cf0cf0cf0ce0ce0ce0ce0ce0ce0790790790790790790790200200200200200200cd0cd0cd0cd0cd0cd0cd0cc0cc0cc0cc0cc0cc0cb0cb0cb0cb0cb0cb0510510510510510510510200200200200200200ca0ca0ca0ca0ca0ca0ca0c90c90c90c90c90c90c80c80c80c80c80c80c80c70c70c70c70c70c70270270270270270270200200200200200200200200200200200200200bb0bb0bb0bb0bb0bb0bb0200200200200200200d00d00d00d00d00d00d009d09d09d09d09d09d0200200200200200200cf0cf0cf0cf0cf0cf0cf0ce0ce0ce0ce0ce0ce0790790790790790790790200200200200200200cd0cd0cd0cd0cd0cd0cd0cc0cc0cc0cc0cc0cc0cb0cb0cb0cb0cb0cb0510510510510510510510200200200200200200ca0ca0ca0ca0ca0ca0ca0c90c90c90c90c90c90c80c80c80c80c80c80c80c70c70c70c70c70c70270270270270270270200200200200200200200c60c60c60c60c60c60c50c50c50c50c50c50c50c40c40c40c40c40c40c30c30c30c30c30c30c30c20c20c20c20c20c20210210210210210210200200200200200200200200200200200200200bb0bb0bb0bb0bb0bb0bb0200200200200200200d00d00d00d00d00d00d009d09d09d09d09d09d0200200200200200200cf0cf0cf0cf0cf0cf0cf0ce0ce0ce0ce0ce0ce0790790790790790790790200200200200200200cd0cd0cd0cd0cd0cd0cd0cc0cc0cc0cc0cc0cc0cb0cb0cb0cb0cb0cb0510510510510510510510200200200200200200ca0ca0ca0ca0ca0ca0ca0c90c90c90c90c90c90c80c80c80c80c80c80c80c70c70c70c70c70c70270270270270270270200200200200200200200c60c60c60c60c60c60c50c50c50c50c50c50c50c40c40c40c40c40c40c30c30c30c30c30c30c30c20c20c20c20c20c20210210210210210210200200200200200200200c10c10c10c10c10c10c00c00c00c00c00c00c00bf0bf0bf0bf0bf0bf0be0be0be0be0be0be0be0bd0bd0bd0bd0bd0bd0bc0bc0bc0bc0bc0bc0190190190190190190190200200200200200200bb0bb0bb0bb0bb0bb0bb0200200200200200200ba0ba0ba0ba0ba0ba0ba09d09d09d09d09d09d0200200200200200200b90b90b90b90b90b90b90b80b80b80b80b80b80790790790790790790790200200200200200200b70b70b70b70b70b70b70b60b60b60b60b60b60b50b50b50b50b50b50510510510510510510510200200200200200200b40b40b40b40b40b40b40b30b30b30b30b30b30b20b20b20b20b20b20b20b10b10b10b10b10b10270270270270270270200200200200200200200b00b00b00b00b00b00af0af0af0af0af0af0af0ae0ae0ae0ae0ae0ae0ad0ad0ad0ad0ad0ad0ad0ac0ac0ac0ac0ac0ac0210210210210210210200200200200200200200ab0ab0ab0ab0ab0ab0aa0aa0aa0aa0aa0aa0aa0a90a90a90a90a90a90a80a80a80a80a80a80a80a70a70a70a70a70a70a60a60a60a60a60a60190190190190190190190a50a50a50a50a50a50a40a40a40a40a40a40a40a30a30a30a30a30a30a20a20a20a20a20a20a20a10a10a10a10a10a10a00a00a00a00a00a009f09f09f09f09f09f09f02002002002002002009e09e09e09e09e09e09e09d09d09d09d09d09d02002002002002002002009c09c09c09c09c09c09b09b09b09b09b09b07907907907907907907902002002002002002009a09a09a09a09a09a09a09909909909909909909809809809809809809805105105105105105102002002002002002009709709709709709709709609609609609609609509509509509509509509409409409409409402702702702702702702702002002002002002009309309309309309309209209209209209209209109109109109109109009009009009009009008f08f08f08f08f08f02102102102102102102102002002002002002008e08e08e08e08e08e08d08d08d08d08d08d08d08c08c08c08c08c08c08b08b08b08b08b08b08b08a08a08a08a08a08a08908908908908908908901901901901901901908808808808808808808708708708708708708708608608608608608608508508508508508508508408408408408408408308308308308308308308208208208208208208108108108108108108008008008008008008007f07f07f07f07f07f07e07e07e07e07e07e07e07d07d07d07d07d07d07c07c07c07c07c07c07c02002002002002002007b07b07b07b07b07b07a07a07a07a07a07a07a07907907907907907902002002002002002002007807807807807807807707707707707707707707607607607607607605105105105105105102002002002002002002007507507507507507507407407407407407407407307307307307307307207207207207207207202702702702702702702002002002002002007107107107107107107107007007007007007006f06f06f06f06f06f06f06e06e06e06e06e06e06d06d06d06d06d06d06d02102102102102102102002002002002002006c06c06c06c06c06c06c06b06b06b06b06b06b06a06a06a06a06a06a06a06906906906906906906806806806806806806806706706706706706701901901901901901906606606606606606606606506506506506506506406406406406406406406306306306306306306206206206206206206206106106106106106106006006006006006005f05f05f05f05f05f05f05e05e05e05e05e05e05d05d05d05d05d05d05d05c05c05c05c05c05c05b05b05b05b05b05b05b05a05a05a05a05a05a05905905905905905905805805805805805805805705705705705705705605605605605605605605505505505505505502002002002002002002005405405405405405405305305305305305305205205205205205205205105105105105105102002002002002002002005005005005005005004f04f04f04f04f04f04f04e04e04e04e04e04e04d04d04d04d04d04d02702702702702702702702002002002002002004c04c04c04c04c04c04c04b04b04b04b04b04b04a04a04a04a04a04a04a04904904904904904904804804804804804802102102102102102102102002002002002002004704704704704704704704604604604604604604504504504504504504504404404404404404404304304304304304304204204204204204204201901901901901901904104104104104104104104004004004004004003f03f03f03f03f03f03f03e03e03e03e03e03e03d03d03d03d03d03d03c03c03c03c03c03c03c03b03b03b03b03b03b03a03a03a03a03a03a03a03903903903903903903803803803803803803803703703703703703703603603603603603603503503503503503503503403403403403403403303303303303303303303203203203203203203103103103103103103103003003003003003002f02f02f02f02f02f02e02e02e02e02e02e02e02d02d02d02d02d02d02c02c02c02c02c02c02c02002002002002002002b02b02b02b02b02b02b02a02a02a02a02a02a02902902902902902902802802802802802802802702702702702702702002002002002002002002602602602602602602502502502502502502502402402402402402402302302302302302302202202202202202202202102102102102102102002002002002002002001f01f01f01f01f01f01e01e01e01e01e01e01e01d01d01d01d01d01d01c01c01c01c01c01c01b01b01b01b01b01b01b01a01a01a01a01a01a01901901901901901901901801801801801801801701701701701701701701601601601601601601501501501501501501401401401401401401401301301301301301301201201201201201201201101101101101101101001001001001001001000f00f00f00f00f00f00e00e00e00e00e00e00d00d00d00d00d00d00d00c00c00c00c00c00c00b00b00b00b00b00b00b00a00a00a00a00a00a009009009009009009009008008008008008008007007007007007007006006006006006006006005005005005005005004004004004004004004003003003003003003002002002002002002002001001001001001001000000000000000000
theorem valid3_14 : checkProfile 8 {1,2,3} 209 data3_14 indices3_14 = true := by
  decide +kernel

def data3_15 : ℕ := 0x7e900000091800000054000000000000000000000157e9000000918000000b4000000000000000000000157e9000001308000000c4000000000000000000000127e90000009180000012c000000000000000000000157e9000001308000001b0000000000000000000000127e9000001c980000013c000000000000000000000127e9000000918000001c0000000000000000000000157e9000001308000002c8000000000000000000000127e9000001c98000002bc000000000000000000000157e90000025e0000001e0000000000000000000000127e9000000918000002700000000000000000000000c7e9000001308000004180000000000000000000000e7e9000001c98000004800000000000000000000000c7e90000025e0000004100000000000000000000000e7e9000002e60000002980000000000000000000000c7e900000091800000338000000000000000000000067e9000001308000005a0000000000000000000000077e9000001c9800000698000000000000000000000067e90000025e0000006a8000000000000000000000077e9000002e6000000590000000000000000000000067e900000358000000360000000000000000000000067e9000000918000000000000000000000000000001c7e9000000918000000540000000e0000000000000077e9000000918000000b40000000c0000000000000077e9000001308000000c40000000e0000000000000067e90000009180000012c0000000c0000000000000077e9000001308000001b00000000e0000000000000067e9000001c980000013c0000000c0000000000000067e9000000918000001c00000000c0000000000000077e9000001308000002c80000000e0000000000000067e9000001c98000002bc0000000c0000000000000077e90000025e0000001e00000000e0000000000000067e9000000918000002700000000c0000000000000067e9000001308000004180000000e0000000000000077e9000001c98000004800000000c0000000000000067e90000025e0000004100000000c0000000000000077e9000002e60000002980000000e0000000000000067e9000000918000003380000000c0000000000000067e9000001308000005a00000000e0000000000000077e9000001c98000006980000000c0000000000000067e90000025e0000006a80000000e0000000000000077e9000002e60000005900000000c0000000000000067e9000003580000003600000000c0000000000000067e9000000918000003f0000000000000000000000067e900000130800000718000000000000000000000077e9000001c98000008dc000000000000000000000067e90000025e000000970000000000000000000000077e9000002e60000008e0000000000000000000000067e900000358000000708000000000000000000000067e9000003b1800000410000000000000000000000077e9000000918000000540000001c0000000000000077e9000001308000000000000000000000000000001e7e9000000918000000b4000000260000000000000067e9000001308000000c40000002a0000000000000067e90000009180000012c000000240000000000000077e9000001308000001b0000000360000000000000067e9000001c980000013c000000260000000000000077e9000000918000001c0000000240000000000000077e9000001308000002c8000000360000000000000067e9000001c98000002bc000000320000000000000077e90000025e0000001e0000000280000000000000067e900000091800000270000000240000000000000067e900000130800000418000000360000000000000077e9000001c9800000480000000320000000000000067e90000025e000000410000000320000000000000077e9000002e60000002980000002a0000000000000067e900000091800000338000000240000000000000067e9000001308000005a0000000360000000000000077e9000001c9800000698000000320000000000000067e90000025e0000006a8000000340000000000000077e9000002e6000000590000000320000000000000067e900000358000000360000000260000000000000077e9000000918000003f00000001a0000000000000067e900000130800000718000000260000000000000077e9000001c98000008dc000000280000000000000067e90000025e000000970000000260000000000000077e9000002e60000008e0000000280000000000000067e900000358000000708000000240000000000000077e9000003b1800000410000000180000000000000067e900000130800000868000000000000000000000067e9000001c9800000af4000000000000000000000077e90000025e000000c4c000000000000000000000067e9000002e6000000c44000000000000000000000077e900000358000000af0000000000000000000000067e9000003b1800000850000000000000000000000077e9000000918000000b4000000400000000000000067e9000001308000000c4000000460000000000000077e9000001c9800000000000000000000000000000297e90000009180000012c0000004a0000000000000067e9000001308000001b00000006c0000000000000077e9000001c980000013c0000004e0000000000000067e9000000918000001c0000000480000000000000067e9000001308000002c8000000780000000000000077e9000001c98000002bc000000720000000000000067e90000025e0000001e0000000500000000000000077e900000091800000270000000480000000000000077e900000130800000418000000780000000000000067e9000001c98000004800000007e0000000000000077e90000025e000000410000000720000000000000067e9000002e6000000298000000520000000000000077e900000091800000338000000480000000000000077e9000001308000005a0000000780000000000000067e9000001c98000006980000007e0000000000000077e90000025e0000006a8000000820000000000000067e9000002e6000000590000000720000000000000077e9000003580000003600000004e0000000000000067e9000000918000003f0000000400000000000000077e900000130800000718000000660000000000000067e9000001c98000008dc000000760000000000000077e90000025e000000970000000720000000000000067e9000002e60000008e0000000760000000000000077e900000358000000708000000620000000000000067e9000003b18000004100000003e0000000000000067e900000130800000868000000400000000000000077e9000001c9800000af40000004e0000000000000067e90000025e000000c4c0000004e0000000000000077e9000002e6000000c440000004e0000000000000067e900000358000000af00000004c0000000000000077e9000003b18000008500000003c0000000000000067e9000001c9800000cc8000000000000000000000067e90000025e000000ee4000000000000000000000077e9000002e6000000fa0000000000000000000000067e900000358000000ed4000000000000000000000077e9000003b1800000cb8000000000000000000000067e90000009180000012c000000700000000000000067e9000001308000001b0000000a20000000000000067e9000001c980000013c000000760000000000000077e90000025e0000000000000000000000000000002e7e9000000918000001c00000007a0000000000000067e9000001308000002c8000000c80000000000000077e9000001c98000002bc000000c00000000000000067e90000025e0000001e0000000860000000000000067e900000091800000270000000780000000000000077e900000130800000418000000d40000000000000067e9000001c9800000480000000e40000000000000077e90000025e000000410000000cc0000000000000067e9000002e6000000298000000880000000000000067e900000091800000338000000780000000000000077e9000001308000005a0000000d40000000000000067e9000001c9800000698000000f00000000000000077e90000025e0000006a8000000f60000000000000067e9000002e6000000590000000cc0000000000000067e900000358000000360000000820000000000000077e9000000918000003f0000000720000000000000077e900000130800000718000000c00000000000000067e9000001c98000008dc000000ea0000000000000077e90000025e000000970000000f20000000000000067e9000002e60000008e0000000ec0000000000000067e900000358000000708000000ba0000000000000077e9000003b1800000410000000720000000000000067e9000001308000008680000009a0000000000000077e9000001c9800000af4000000c20000000000000067e90000025e000000c4c000000ce0000000000000077e9000002e6000000c44000000d00000000000000067e900000358000000af0000000be0000000000000067e9000003b1800000850000000920000000000000077e9000001c9800000cc8000000760000000000000067e90000025e000000ee4000000800000000000000077e9000002e6000000fa0000000840000000000000067e900000358000000ed40000007e0000000000000077e9000003b1800000cb8000000700000000000000067e90000025e000001120000000000000000000000067e9000002e60000012a0000000000000000000000077e900000358000001294000000000000000000000067e9000003b1800001104000000000000000000000077e9000000918000001c0000000ae0000000000000077e9000001308000002c8000001160000000000000067e9000001c98000002bc0000010e0000000000000067e90000025e0000001e0000000bc0000000000000077e9000002e6000000000000000000000000000000327e900000091800000270000000b60000000000000067e9000001308000004180000013e0000000000000077e9000001c9800000480000001580000000000000067e90000025e000000410000001360000000000000067e9000002e6000000298000000ca0000000000000077e9000003580000000000000000000000000000002c7e900000000000000000000000000000000000001237e900000091800000338000000b40000000000000067e9000001308000005a00000014a0000000000000077e9000001c98000006980000017c0000000000000067e90000025e0000006a8000001840000000000000067e9000002e6000000590000001400000000000000077e900000358000000360000000c60000000000000067e9000003b1800000000000000000000000000000277e9000000918000003f0000000ae0000000000000067e900000130800000718000001340000000000000077e9000001c98000008dc000001840000000000000067e90000025e000000970000001980000000000000067e9000002e60000008e0000001880000000000000077e9000003580000007080000012c0000000000000067e9000003b1800000410000000b40000000000000077e9000001308000008680000010e0000000000000067e9000001c9800000af40000015c0000000000000077e90000025e000000c4c000001820000000000000067e9000002e6000000c44000001860000000000000067e900000358000000af0000001580000000000000077e9000003b1800000850000001040000000000000067e9000001c9800000cc8000001120000000000000077e90000025e000000ee4000001320000000000000067e9000002e6000000fa0000001480000000000000077e900000358000000ed4000001300000000000000067e9000003b1800000cb8000001080000000000000067e90000025e000001120000000b60000000000000077e9000002e60000012a0000000c20000000000000067e900000358000001294000000c20000000000000077e9000003b1800001104000000ae0000000000000067e9000002e600000152c000000000000000000000077e9000003580000015e0000000000000000000000067e9000003b180000151400000000000000000000006
def indices3_15 : ℕ := 0x200200200200200200200200200200200200200bb0bb0bb0bb0bb0bb0bb0200200200200200200d00d00d00d00d00d00d009d09d09d09d09d09d0200200200200200200cf0cf0cf0cf0cf0cf0cf0ce0ce0ce0ce0ce0ce0790790790790790790790200200200200200200cd0cd0cd0cd0cd0cd0cd0cc0cc0cc0cc0cc0cc0cb0cb0cb0cb0cb0cb0510510510510510510510200200200200200200ca0ca0ca0ca0ca0ca0ca0c90c90c90c90c90c90c80c80c80c80c80c80c80c70c70c70c70c70c70270270270270270270200200200200200200200200200200200200200bb0bb0bb0bb0bb0bb0bb0200200200200200200d00d00d00d00d00d00d009d09d09d09d09d09d0200200200200200200cf0cf0cf0cf0cf0cf0cf0ce0ce0ce0ce0ce0ce0790790790790790790790200200200200200200cd0cd0cd0cd0cd0cd0cd0cc0cc0cc0cc0cc0cc0cb0cb0cb0cb0cb0cb0510510510510510510510200200200200200200ca0ca0ca0ca0ca0ca0ca0c90c90c90c90c90c90c80c80c80c80c80c80c80c70c70c70c70c70c70270270270270270270200200200200200200200c60c60c60c60c60c60c50c50c50c50c50c50c50c40c40c40c40c40c40c30c30c30c30c30c30c30c20c20c20c20c20c20210210210210210210200200200200200200200200200200200200200bb0bb0bb0bb0bb0bb0bb0200200200200200200d00d00d00d00d00d00d009d09d09d09d09d09d0200200200200200200cf0cf0cf0cf0cf0cf0cf0ce0ce0ce0ce0ce0ce0790790790790790790790200200200200200200cd0cd0cd0cd0cd0cd0cd0cc0cc0cc0cc0cc0cc0cb0cb0cb0cb0cb0cb0510510510510510510510200200200200200200ca0ca0ca0ca0ca0ca0ca0c90c90c90c90c90c90c80c80c80c80c80c80c80c70c70c70c70c70c70270270270270270270200200200200200200200c60c60c60c60c60c60c50c50c50c50c50c50c50c40c40c40c40c40c40c30c30c30c30c30c30c30c20c20c20c20c20c20210210210210210210200200200200200200200c10c10c10c10c10c10c00c00c00c00c00c00c00bf0bf0bf0bf0bf0bf0be0be0be0be0be0be0be0bd0bd0bd0bd0bd0bd0bc0bc0bc0bc0bc0bc0190190190190190190190200200200200200200bb0bb0bb0bb0bb0bb0bb0200200200200200200ba0ba0ba0ba0ba0ba0ba09d09d09d09d09d09d0200200200200200200b90b90b90b90b90b90b90b80b80b80b80b80b80790790790790790790790200200200200200200b70b70b70b70b70b70b70b60b60b60b60b60b60b50b50b50b50b50b50510510510510510510510200200200200200200b40b40b40b40b40b40b40b30b30b30b30b30b30b20b20b20b20b20b20b20b10b10b10b10b10b10270270270270270270200200200200200200200b00b00b00b00b00b00af0af0af0af0af0af0af0ae0ae0ae0ae0ae0ae0ad0ad0ad0ad0ad0ad0ad0ac0ac0ac0ac0ac0ac0210210210210210210200200200200200200200ab0ab0ab0ab0ab0ab0aa0aa0aa0aa0aa0aa0aa0a90a90a90a90a90a90a80a80a80a80a80a80a80a70a70a70a70a70a70a60a60a60a60a60a60190190190190190190190a50a50a50a50a50a50a40a40a40a40a40a40a40a30a30a30a30a30a30a20a20a20a20a20a20a20a10a10a10a10a10a10a00a00a00a00a00a009f09f09f09f09f09f09f02002002002002002009e09e09e09e09e09e09e09d09d09d09d09d09d02002002002002002002009c09c09c09c09c09c09b09b09b09b09b09b07907907907907907907902002002002002002009a09a09a09a09a09a09a09909909909909909909809809809809809809805105105105105105102002002002002002009709709709709709709709609609609609609609509509509509509509509409409409409409402702702702702702702702002002002002002009309309309309309309209209209209209209209109109109109109109009009009009009009008f08f08f08f08f08f02102102102102102102102002002002002002008e08e08e08e08e08e08d08d08d08d08d08d08d08c08c08c08c08c08c08b08b08b08b08b08b08b08a08a08a08a08a08a08908908908908908908901901901901901901908808808808808808808708708708708708708708608608608608608608508508508508508508508408408408408408408308308308308308308308208208208208208208108108108108108108008008008008008008007f07f07f07f07f07f07e07e07e07e07e07e07e07d07d07d07d07d07d07c07c07c07c07c07c07c02002002002002002007b07b07b07b07b07b07a07a07a07a07a07a07a07907907907907907902002002002002002002007807807807807807807707707707707707707707607607607607607605105105105105105102002002002002002002007507507507507507507407407407407407407407307307307307307307207207207207207207202702702702702702702002002002002002007107107107107107107107007007007007007006f06f06f06f06f06f06f06e06e06e06e06e06e06d06d06d06d06d06d06d02102102102102102102002002002002002006c06c06c06c06c06c06c06b06b06b06b06b06b06a06a06a06a06a06a06a06906906906906906906806806806806806806806706706706706706701901901901901901906606606606606606606606506506506506506506406406406406406406406306306306306306306206206206206206206206106106106106106106006006006006006005f05f05f05f05f05f05f05e05e05e05e05e05e05d05d05d05d05d05d05d05c05c05c05c05c05c05b05b05b05b05b05b05b05a05a05a05a05a05a05905905905905905905805805805805805805805705705705705705705605605605605605605605505505505505505502002002002002002002005405405405405405405305305305305305305205205205205205205205105105105105105102002002002002002002005005005005005005004f04f04f04f04f04f04f04e04e04e04e04e04e04d04d04d04d04d04d02702702702702702702702002002002002002004c04c04c04c04c04c04c04b04b04b04b04b04b04a04a04a04a04a04a04a04904904904904904904804804804804804802102102102102102102102002002002002002004704704704704704704704604604604604604604504504504504504504504404404404404404404304304304304304304204204204204204204201901901901901901904104104104104104104104004004004004004003f03f03f03f03f03f03f03e03e03e03e03e03e03d03d03d03d03d03d03c03c03c03c03c03c03c03b03b03b03b03b03b03a03a03a03a03a03a03a03903903903903903903803803803803803803803703703703703703703603603603603603603503503503503503503503403403403403403403303303303303303303303203203203203203203103103103103103103103003003003003003002f02f02f02f02f02f02e02e02e02e02e02e02e02d02d02d02d02d02d02c02c02c02c02c02c02c02002002002002002002b02b02b02b02b02b02b02a02a02a02a02a02a02902902902902902902802802802802802802802702702702702702702002002002002002002002602602602602602602502502502502502502502402402402402402402302302302302302302202202202202202202202102102102102102102002002002002002002001f01f01f01f01f01f01e01e01e01e01e01e01e01d01d01d01d01d01d01c01c01c01c01c01c01b01b01b01b01b01b01b01a01a01a01a01a01a01901901901901901901901801801801801801801701701701701701701701601601601601601601501501501501501501401401401401401401401301301301301301301201201201201201201201101101101101101101001001001001001001000f00f00f00f00f00f00e00e00e00e00e00e00d00d00d00d00d00d00d00c00c00c00c00c00c00b00b00b00b00b00b00b00a00a00a00a00a00a009009009009009009009008008008008008008007007007007007007006006006006006006006005005005005005005004004004004004004004003003003003003003002002002002002002002001001001001001001000000000000000000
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
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed
