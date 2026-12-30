import Uniform2752LargeFirstAlphabet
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

theorem extract_mix (D : Miss) (ts : List Target) (h : ℕ) :
    let B := mix 1 D ts + 1
    mix B D ts / B^h % B = aggregate ts D h := by
  let n := h + (ts.map fun t => t.runs.length).sum + 1
  have hn : ∀ t ∈ ts, t.runs.length < n := by
    intro t ht
    have m : t.runs.length ∈ ts.map (fun t => t.runs.length) := List.mem_map_of_mem ht
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ m
    unfold n
    omega
  intro B
  rw [← aggregate_mix B D ts n hn]
  refine extract_series _ _ _ ?_ h (by unfold n; omega)
  intro i hi
  apply Nat.lt_succ_of_le
  rw [← aggregate_mix 1 D ts n hn]
  simp only [series,one_pow,mul_one]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)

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

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed
