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

def series (n B : ℕ) (p : ℕ → ℕ) := ∑ i ∈ range n, p i * B^i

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
      rw [row,layer,linear,ih _ (by omega),ih n lt]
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
