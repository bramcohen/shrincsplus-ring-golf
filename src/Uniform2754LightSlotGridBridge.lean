import Uniform2754LightSlotGrid
import Uniform2754LightArrivalExpansion

/-! UNTESTED. Expand each counted group into its individual slots.
The q16 packed profile then agrees with the original late-stride digits
through total count eight. -/
namespace Uniform2754.LightSlotGrid
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate.ArrivalExpansion
open Short2755.Primary.RootGame.Alias29.Reentry.Paired (Window)
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse (incomingWord incomingWord_expansion)
open Alias29.Radix
set_option maxHeartbeats 1600000

def rates : List SlotGroup → Rates
  | [] => []
  | g :: gs => List.replicate g.count (g.early,g.late) ++ rates gs

private theorem table_congr (a b q : ℕ) (xs : Rates) (gs : List SlotGroup)
    (h : ∀ n ≤ q, ∀ e ≤ n, table xs n e = entry q gs n e)
    (n e : ℕ) (hn : n ≤ q) (he : e ≤ n) :
    table ((a,b) :: xs) n e = advance a b (entry q gs) n e := by
  simp only [table, nextTable, advance, h n hn e he]
  have early : table xs (n-1) (e-1) = entry q gs (n-1) (e-1) :=
    h (n-1) (by omega) (e-1) (by omega)
  rw [early]
  by_cases hl : e < n
  · rw [h (n-1) (by omega) e (by omega)]
  · simp only [if_neg hl]

theorem table_entry (q : ℕ) (gs : List SlotGroup) :
    slotCount gs ≤ q → ∀ n ≤ q, ∀ e ≤ n, table (rates gs) n e = entry q gs n e := by
  induction gs with
  | nil =>
    intro _ n hn e he
    simp only [rates, table, entry, expansion]
    rw [Nat.succ_mul]
    by_cases z : n = 0
    · simp [z, show e = 0 by omega]
    · rw [if_neg (by omega), if_neg (by omega)]
  | cons g gs tail =>
    obtain ⟨m,a,b⟩ := g
    induction m with
    | zero =>
      intro hc n hn e he
      simp only [rates, List.replicate_zero, List.nil_append, entry, expansion_zero_head]
      exact tail (by simpa [slotCount] using hc) n hn e he
    | succ m ih =>
      intro hc n hn e he
      simp only [slotCount] at hc
      have prev := ih (by simp only [slotCount]; omega)
      rw [entry_succ q a b m gs n e (by omega) he hn]
      have r : rates (⟨m+1,a,b⟩ :: gs) = (a,b) :: rates (⟨m,a,b⟩ :: gs) := by
        simp only [rates, List.replicate_succ, List.cons_append]
      rw [r]
      exact table_congr a b q _ _ prev n e hn he

theorem grid_incoming (u b : ℕ) (w : Window)
    (hc : slotCount (groups w u b 16) ≤ 16) (n e : ℕ) (hn : n < 9) (he : e ≤ n) :
    lanes (rates (groups w u b 16)) (9*n+e) =
      incomingWord u b 16 w (e+17*(n-e)) := by
  rw [lanes, show (9*n+e)%9 = e by omega, show (9*n+e)/9 = n by omega,
    if_pos (by omega), table_entry 16 _ hc n (by omega) e he, entry, incomingWord_expansion]

#print axioms table_entry
#print axioms grid_incoming

open Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty (erased)
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate (trim)
open Short2755.Primary.RootGame.Alias29.Reentry.Paired (rateUnit enter)
open Short2755.Primary.RootGame.Alias29.Reentry (den num)

private theorem count_add (xs ys : List SlotGroup) :
    slotCount (xs ++ ys) = slotCount xs + slotCount ys := by
  induction xs with
  | nil => simp [slotCount]
  | cons g xs ih => simp only [List.cons_append, slotCount, ih, Nat.add_assoc]

private theorem count_age (w : Window) (u b age t n : ℕ) (h : n = 0 → t = 0) :
    slotCount (slots w u b age t n) = n := by
  simp only [slots, slotCount]
  by_cases z : n = 0
  · simp [z, h z]
  · split <;> omega

open Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty (eraseThree)

theorem count_at (w : Window) (u b q : ℕ) (size : w.k+w.x+w.y+w.z ≤ q)
    (hy : w.y = 0 → (erased w).ty = 0) (hz : w.z = 0 → (erased w).tz = 0) :
    slotCount (groups w u b q) = q-w.k-w.x := by
  rw [groups, count_add, count_add, count_age _ _ _ _ _ _ hy, count_age _ _ _ _ _ _ hz]
  simp only [slotCount]
  omega

theorem count_q16 (w : Window) (u b : ℕ) (size : w.k+w.x+w.y+w.z ≤ 16)
    (hy : w.y = 0 → (erased w).ty = 0) (hz : w.z = 0 → (erased w).tz = 0) :
    slotCount (groups w u b 16) = 16-w.k-w.x :=
  count_at w u b 16 size hy hz

theorem groups_le (w : Window) (u b q : ℕ) (size : w.k+w.x+w.y+w.z ≤ q)
    (hy : w.y = 0 → w.ty = 0) (hz : w.z = 0 → w.tz = 0) :
    slotCount (groups w u b q) ≤ q := by
  rw [count_at w u b q size (fun h => by simp [erased, eraseThree, hy h])
    (fun h => by simp [erased, eraseThree, hz h])]
  omega

#print axioms groups_le

private theorem length_rates (gs : List SlotGroup) : (rates gs).length = slotCount gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [rates, List.length_append, List.length_replicate, ih, slotCount]

private theorem mass_le (xs : Rates) (h : ∀ x ∈ xs, x.1 ≤ 8 ∧ x.2 ≤ 8) :
    mass xs ≤ 17^xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    obtain ⟨ha,hb⟩ := h (a,b) (by simp)
    have prev := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have ea : a * mass xs ≤ 8 * mass xs := Nat.mul_le_mul_right _ ha
    have eb : b * mass xs ≤ 8 * mass xs := Nat.mul_le_mul_right _ hb
    rw [mass, List.length_cons, pow_succ]
    omega

private theorem rates_small (gs : List SlotGroup)
    (h : ∀ g ∈ gs, g.early ≤ 8 ∧ g.late ≤ 8) :
    ∀ x ∈ rates gs, x.1 ≤ 8 ∧ x.2 ≤ 8 := by
  induction gs with
  | nil => simp [rates]
  | cons g gs ih =>
    intro x hx
    rw [rates, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | hx
    · exact h g (by simp)
    · exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) x hx

private theorem rate_bound (w : Window) (u a c : ℕ) (d : Bool) (hc : c ≤ 4) :
    rateUnit u 6 d a (trim w a c) ≤ 8 := by
  have ht : trim w a c ≤ 4 := by unfold trim; split <;> omega
  rw [rateUnit, show den u 6 / 4096 = 1 by norm_num [den], Nat.mul_one]
  unfold enter
  split_ifs <;> omega

theorem mass_q16 (w : Window) (u : ℕ) (hc : slotCount (groups w u 6 16) ≤ 16) :
    mass (rates (groups w u 6 16)) < 2^352 := by
  have bound : ∀ g ∈ groups w u 6 16, g.early ≤ 8 ∧ g.late ≤ 8 := by
    intro g hg
    simp only [groups, slots, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨rate_bound w u _ _ _ (by decide), rate_bound w u _ _ _ (by decide)⟩
      | exact ⟨show num u 6 ≤ 8 by simp [num], show num u 6 ≤ 8 by simp [num]⟩
  have h := mass_le _ (rates_small _ bound)
  rw [length_rates] at h
  exact h.trans_lt ((Nat.pow_le_pow_right (by decide : 0 < 17) hc).trans_lt (by decide))

#print axioms count_q16
#print axioms mass_q16

theorem encode_q16 (w : Window) (u : ℕ) (size : w.k+w.x+w.y+w.z ≤ 16)
    (hy : w.y = 0 → (erased w).ty = 0) (hz : w.z = 0 → (erased w).tz = 0) :
    packed (2^352) (rates (groups w u 6 16)) =
      encode (2^352) 81 (lanes (rates (groups w u 6 16))) := by
  apply packed_encode _ (by decide)
  apply mass_q16
  rw [count_q16 w u 6 size hy hz]
  omega

#print axioms encode_q16

/-- A tag of three suppresses the middle rate. It reserves one top
slot and returns the other slot to the plain population. -/
def plainCount (n t : ℕ) := n - min n (if t = 3 then 1 else t)

def extras (n t : ℕ) (mid top : ℕ × ℕ) : Rates :=
  if n = 0 ∨ t = 0 then []
  else if t = 1 then [mid]
  else if t = 2 ∧ 1 < n then [mid, top]
  else [top]

private def splitRates (n t : ℕ) (p m h : ℕ × ℕ) : Rates :=
  let a := if t = 3 then 2 else t
  let k := min a n
  let hi := if a = 2 then 1 else 0
  List.replicate (n-k) p ++ (List.replicate (k-hi) (if t = 3 then p else m) ++
    List.replicate hi h)

private theorem split_eq (n t : ℕ) (p m h : ℕ × ℕ) (ht : t ≤ 3) (hz : n = 0 → t = 0) :
    splitRates n t p m h = List.replicate (plainCount n t) p ++ extras n t m h := by
  cases n with
  | zero => simp [hz rfl, splitRates, plainCount, extras]
  | succ n =>
    cases n with
    | zero => interval_cases t <;> rfl
    | succ n =>
      have last : List.replicate (n+1) p = List.replicate n p ++ [p] := by
        rw [List.replicate_add] <;> rfl
      have a : min 1 (n+2) = 1 := min_eq_left (by omega)
      have b : min 2 (n+2) = 2 := min_eq_left (by omega)
      have c : min (n+2) 1 = 1 := min_eq_right (by omega)
      have d : min (n+2) 2 = 2 := min_eq_right (by omega)
      change splitRates (n+2) t p m h =
        List.replicate (plainCount (n+2) t) p ++ extras (n+2) t m h
      interval_cases t <;>
        simp [splitRates, plainCount, extras, a, b, c, d, last, List.append_assoc,
          show 1 < n+2 by omega, show n+2-1 = n+1 by omega] <;> rfl

private theorem rates_append (xs ys : List SlotGroup) :
    rates (xs ++ ys) = rates xs ++ rates ys := by
  induction xs with
  | nil => rfl
  | cons g xs ih => simp only [List.cons_append, rates, ih, List.append_assoc]


private theorem yellow (w : Window) (u : ℕ) (ht : w.ty ≤ 3) (hz : w.y = 0 → w.ty = 0) :
    rates (slots w u 6 2 (erased w).ty w.y) =
      List.replicate (plainCount w.y w.ty) (0,2) ++ extras w.y w.ty (0,4) (8,8) := by
  rw [← split_eq w.y w.ty (0,2) (0,4) (8,8) ht hz]
  by_cases h : w.ty = 3 <;>
    simp [slots, rates, splitRates, erased, eraseThree, rateUnit, trim, enter, den, h]

private theorem blue (w : Window) (u : ℕ) (ht : w.tz ≤ 3) (hz : w.z = 0 → w.tz = 0) :
    rates (slots w u 6 3 (erased w).tz w.z) =
      List.replicate (plainCount w.z w.tz) (2,2) ++ extras w.z w.tz (4,2) (8,2) := by
  rw [← split_eq w.z w.tz (2,2) (4,2) (8,2) ht hz]
  by_cases h : w.tz = 3 <;>
    simp [slots, rates, splitRates, erased, eraseThree, rateUnit, trim, enter, den, h]

def profileRates (N y z ty tz : ℕ) : Rates :=
  extras z tz (4,2) (8,2) ++ (extras y ty (0,4) (8,8) ++
    (List.replicate (N-y-z) (1,1) ++ (List.replicate (plainCount z tz) (2,2) ++
      List.replicate (plainCount y ty) (0,2))))

theorem profile_packed (B u : ℕ) (w : Window) (ty : w.ty ≤ 3) (tz : w.tz ≤ 3)
    (hy : w.y = 0 → w.ty = 0) (hz : w.z = 0 → w.tz = 0) :
    packed B (profileRates (16-w.k-w.x) w.y w.z w.ty w.tz) =
      packed B (rates (groups w u 6 16)) := by
  apply packed_perm
  rw [groups, rates_append, rates_append, yellow w u ty hy, blue w u tz hz]
  apply Multiset.coe_eq_coe.mp
  simp only [profileRates, rates, show num u 6 = 1 by norm_num [num],
    List.append_nil, ← Multiset.coe_add]
  ac_rfl

#print axioms profile_packed

/-- Any implementation satisfying the packed step equation can process a
run of identical slots with the natural-number recursor. -/
theorem repeat_eq (B : ℕ) (update : ℕ → ℕ → ℕ → ℕ)
    (hu : ∀ v a b, update v a b = step B v a b) (xs : Rates) (a b n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) (packed B xs) (fun _ v => update v a b) n =
      packed B (List.replicate n (a,b) ++ xs) := by
  simp only [hu]
  exact packed_repeat B a b n xs

theorem plain_eq (B : ℕ) (update : ℕ → ℕ → ℕ → ℕ)
    (hu : ∀ v a b, update v a b = step B v a b) (y z free : ℕ) :
    Nat.rec (motive := fun _ => ℕ)
      (Nat.rec (motive := fun _ => ℕ)
        (Nat.rec (motive := fun _ => ℕ) 1 (fun _ v => update v 0 2) y)
        (fun _ v => update v 2 2) z)
      (fun _ v => update v 1 1) free =
      packed B (List.replicate free (1,1) ++
        (List.replicate z (2,2) ++ List.replicate y (0,2))) := by
  have firstRun := repeat_eq B update hu [] 0 2 y
  simp only [packed, List.append_nil] at firstRun
  rw [firstRun, repeat_eq B update hu, repeat_eq B update hu]

theorem extras_eq (B : ℕ) (update : ℕ → ℕ → ℕ → ℕ)
    (hu : ∀ v a b, update v a b = step B v a b) (xs : Rates)
    (n t : ℕ) (mid top : ℕ × ℕ) :
    (if n = 0 ∨ t = 0 then packed B xs
     else if t = 1 then update (packed B xs) mid.1 mid.2
     else if t = 2 ∧ 1 < n then
       update (update (packed B xs) top.1 top.2) mid.1 mid.2
     else update (packed B xs) top.1 top.2) =
      packed B (extras n t mid top ++ xs) := by
  obtain ⟨a,b⟩ := mid
  obtain ⟨c,d⟩ := top
  unfold extras
  split_ifs <;> simp only [hu, List.nil_append, List.cons_append, packed]

theorem profile_encode (u : ℕ) (w : Window) (size : w.k+w.x+w.y+w.z ≤ 16)
    (ty : w.ty ≤ 3) (tz : w.tz ≤ 3) (hy : w.y = 0 → w.ty = 0) (hz : w.z = 0 → w.tz = 0) :
    packed (2^352) (profileRates (16-w.k-w.x) w.y w.z w.ty w.tz) =
      encode (2^352) 81 (lanes (rates (groups w u 6 16))) := by
  rw [profile_packed _ u w ty tz hy hz]
  apply encode_q16 w u size
  · intro h
    simp [erased, eraseThree, hy h]
  · intro h
    simp [erased, eraseThree, hz h]

#print axioms plain_eq
#print axioms extras_eq
#print axioms profile_encode
/-- Compute the first nine rows together, without building a recursive
table for each entry. The radix is chosen from the full arrival mass. -/
def arrivalGrid (u b q : ℕ) (w : Window) :=
  let xs := rates (groups w u b q)
  let B := mass xs + 2
  (B, packed B xs)

def gridDigit (grid : ℕ × ℕ) (n e : ℕ) :=
  grid.2 / grid.1^(9*n+e) % grid.1

theorem arrivalGrid_eq (u b q : ℕ) (w : Window) (hc : slotCount (groups w u b q) ≤ q)
    (n e : ℕ) (hn : n ≤ 8) (hq : n ≤ q) (he : e ≤ n) :
    gridDigit (arrivalGrid u b q w) n e = incomingWord u b q w (e+(q+1)*(n-e)) := by
  let xs := rates (groups w u b q)
  let B := mass xs + 2
  have digit (v i : ℕ) : unpack B v i = v / B^i % B := by
    induction i generalizing v with
    | zero => simp [unpack]
    | succ i ih => rw [unpack, ih, Nat.div_div_eq_div_mul, pow_succ']
  change packed B xs / B^(9*n+e) % B = _
  rw [← digit, packed_digit B (by unfold B; omega) xs (by unfold B; omega) n e
    (by omega) (by omega), if_pos he]
  unfold xs
  rw [table_entry q _ hc n hq e he, entry, incomingWord_expansion]

#print axioms arrivalGrid_eq

end Uniform2754.LightSlotGrid
