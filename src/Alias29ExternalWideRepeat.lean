import Alias29ExternalWidePay
namespace Short2755.Primary.RootGame.Alias29.External.Wide
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
open ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.Digest (Answer)
open CellChoice.Build
open KeyTail
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
section
section
def lite (f : Failures) : Failures := { f with top := ∅ }
theorem lite_ok {f : Failures} (h : usable f) : usable (lite f) := ⟨h.1,h.2.1,h.2.2.1,by simp [lite]⟩

variable {f : Failures} (h : usable f) (t : Carry)
abbrev data := ofFailures f h
abbrev lowerData := ofFailures (lite f) (lite_ok h)
def miss (x : Answer) := check Search.bare t x && !(good (lowerData h) t x)
theorem nonTop (x : Answer) : good (lowerData h) t x =
    (check Search.bare t x && decide ((read x).1 ∉ f.leaf ∧ (read x).1.2 ∉ f.branch ∧
      (read x).1.2.2 ∉ f.suffix)) := by
  simp [good,lowerData,ofFailures,Census.keep,lite,not_or]
theorem lower_size :
    29*2826625351680 - (614407+512*145)*(29*36) - 12*(512*(29*4992*6)) ≤ size (lowerData h).s := by
  have z := _root_.Alias29.loss f.leaf f.branch f.suffix ∅ (Fintype.card_fin 512)
  have h1 := h.1
  have h2 := h.2.1
  have h3 := h.2.2.1
  rw [card_empty] at z
  have l : 29*2826625351680 - (614407+512*145)*(29*36) - 12*(512*(29*4992*6)) ≤
      _root_.Alias29.live f.leaf f.branch f.suffix ∅ := by omega
  rw [_root_.Alias29.live_eq] at l
  refine le_trans l (le_of_eq ?_)
  unfold size
  apply sum_congr rfl
  intro i _
  have iff : i ∈ (lowerData h).s ↔ ¬ (i ∈ f.leaf ∨ i.2 ∈ f.branch ∨ i.2.2 ∈ f.suffix ∨
      i.2.2.2 ∈ (∅ : Finset (Fin 412))) :=
    ⟨fun a => (mem_filter.mp a).2,fun b => mem_filter.mpr ⟨mem_univ _,b⟩⟩
  split
  next e => exact (if_neg (mt iff.mp (not_not.mpr e))).symm
  next e => exact (if_pos (iff.mpr e)).symm

def tilt := (1:ℚ)/8192
theorem advance : 1/120000 ≤ freq (data h) ∧
    odds Search.bare - freq (lowerData h) ≤ freq (data h) * tilt := by
  have min : 1/120000 ≤ freq (data h) := by
    unfold freq
    rw [Search.fullPrice]
    exact le_trans (by decide +kernel) (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (limits (data h)).1 (by decide +kernel)) (by decide +kernel))
  refine ⟨min,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right min (by decide +kernel : 0 ≤ tilt))
  unfold freq
  rw [Search.fullPrice]
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr (lower_size h)) (by decide +kernel))
    (by decide +kernel)) _) (by decide +kernel)

theorem missMean :
    umean Answer (fun x => if miss h t x then 1 else 0) =
    odds Search.bare - freq (lowerData h) := by
  refine Eq.trans (umean_congr (g:=fun x =>
    (if check Search.bare t x then (1:ℚ) else 0) + (-1)*(if good (lowerData h) t x then 1 else 0)) ?_) ?_
  · intro x
    cases e : check Search.bare t x <;> simp [miss,good,e] <;> split <;> norm_num
  rw [umean_add,umean_mul_left,External.unit,freq_eq]
  ring
#print axioms advance
#print axioms missMean
end

variable {f : Failures} (h : usable f) (t : Carry)
abbrev Cache := Finset (Fin 412) × Search.Cache
def next (s : Cache) (k : ℕ) (x : Answer) : Cache × ℕ :=
  let p := (read x).1
  if p.2.2 ∈ s.2 ∨ p.2.2.2 ∈ f.top \ s.1 then (s,k+1)
  else if miss h t x then
    ((s.1,if p ∈ f.leaf ∨ p.2 ∈ f.branch then s.2 else insert p.2.2 s.2),k)
  else if check Search.bare t x && decide (p.2.2.2 ∈ s.1) then
    ((s.1.erase p.2.2.2,s.2),k)
  else (s,k+1)

def scan (g : Answer → ℚ) : ℕ → Cache → ℕ → ℚ
  | 0,_,_ => 0
  | _+1,_,0 => 0
  | n+1,s,k+1 => umean Answer fun x =>
      (if good (data h) t x then g x else 0) +
      (if good (data h) t x then 0 else
        scan g n (next h t s k x).1 (next h t s k x).2)
def prob := scan h t (fun _ => 1)
def accepted (g : Answer → ℚ) := umean (live (data h) t) (fun x => g x.val)

theorem conditional (g : Answer → ℚ) (n : ℕ) (s : Cache) (k : ℕ) :
    scan h t g n s k = prob h t n s k * accepted h t g := by
  have now : umean Answer (fun x => if good (data h) t x then g x else 0) =
      freq (data h) * accepted h t g := by
    rw [accepted,live,filterMean (fun x => good (data h) t x = true) g,freq_eq,
      ←mul_div_assoc,mul_comm,mul_div_cancel_right₀ _ (freq_pos _).ne']
  unfold prob
  induction n generalizing s k with
  | zero => rw [scan,scan,zero_mul]
  | succ n ih =>
    cases k with
    | zero => rw [scan,scan,zero_mul]
    | succ k =>
      rw [scan,scan,umean_add,umean_add,now,freq_eq,add_mul]
      refine congrArg (fun z => freq (data h) * accepted h t g + z) ?_
      rw [←umean_mul_right]
      apply umean_congr
      intro x
      split
      · rw [zero_mul]
      · exact ih _ _

def allowance (n r : ℕ) := RetryBudget.R ^ n + tilt ^ r
theorem step (n k : ℕ) :
    let a := 1-allowance n (k+1)
    let b := 1-allowance n k
    1-allowance (n+1) (k+1) ≤ a + (b-a)*(odds Search.bare - freq (lowerData h)) +
      (1-a)*freq (data h) := by
  have c := (advance h).1
  have r := mul_le_mul_of_nonneg_right (show 1-freq (data h) ≤ RetryBudget.R by
    unfold RetryBudget.R;linarith) (pow_nonneg (by decide +kernel : 0 ≤ RetryBudget.R) n)
  have d := mul_le_mul_of_nonneg_right (advance h).2
    (pow_nonneg (by decide +kernel : 0 ≤ tilt) k)
  have p := mul_nonneg (sub_nonneg.mpr (show freq (lowerData h) ≤ odds Search.bare from
    (freq_hi _).trans_eq Search.fullPrice.symm))
    (pow_nonneg (by decide +kernel : 0 ≤ tilt) (k+1))
  dsimp only [allowance]
  rw [pow_succ tilt,pow_succ RetryBudget.R]
  rw [pow_succ tilt] at p
  linarith only [r,d,p]

theorem point (n : ℕ) (s : Cache) (k : ℕ) (x : Answer) :
    let e := next h t s k x
    k+1-s.1.card ≤ e.2-e.1.1.card + (miss h t x).toNat := by
  unfold next
  dsimp only
  split
  · simp
  split
  next hm =>
    simp only [hm,Bool.toNat_true]
    omega
  split
  next e =>
    have hz := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp e).2
    simp only [card_erase_of_mem hz]
    have : 0 < s.1.card := card_pos.mpr ⟨_,hz⟩
    omega
  · simp
#print axioms conditional
#print axioms step
#print axioms point
end

variable {f : Failures} (h : usable f) (t : Carry)
theorem nonnegative (n : ℕ) (s : Cache) (k : ℕ) : 0 ≤ prob h t n s k := by
  unfold prob
  induction n generalizing s k with
  | zero => rw [scan]
  | succ n ih =>
    cases k with
    | zero => rw [scan]
    | succ k =>
      rw [scan]
      apply umean_nonneg
      intro x
      split
      · norm_num
      · exact add_nonneg le_rfl (ih _ _)

theorem lower (n : ℕ) (s : Cache) (k r : ℕ) (hk : r+s.1.card ≤ k) :
    1-allowance n r ≤ prob h t n s k := by
  induction n generalizing s k r with
  | zero =>
    refine le_trans ?_ (nonnegative _ _ _ _ _)
    rw [allowance,pow_zero]
    exact sub_nonpos.mpr (le_add_of_nonneg_right (pow_nonneg (by decide +kernel : 0 ≤ tilt) _))
  | succ n ih =>
    cases r with
    | zero =>
      refine le_trans ?_ (nonnegative _ _ _ _ _)
      rw [allowance,pow_zero]
      exact sub_nonpos.mpr (le_add_of_nonneg_left
        (pow_nonneg (by decide +kernel : 0 ≤ RetryBudget.R) _))
    | succ r =>
      cases k with
      | zero => omega
      | succ k =>
        let a := 1-allowance n (r+1)
        let b := 1-allowance n r
        have ba : b ≤ a := by
          unfold b a allowance
          exact sub_le_sub_left (add_le_add le_rfl
            (pow_le_pow_of_le_one (by decide +kernel) (by decide +kernel) (Nat.le_succ _))) _
        unfold prob
        rw [scan]
        refine le_trans (b:=umean Answer fun x =>
          (a + (b-a)*(if miss h t x then 1 else 0)) +
            (1-a)*(if good (data h) t x then 1 else 0)) ?_ ?_
        · rw [umean_add,umean_add,umean_const,umean_mul_left,umean_mul_left,missMean,freq_eq]
          exact step h n r
        apply umean_mono
        intro x
        have p := point h t n s k x
        dsimp only at p
        by_cases g : good (data h) t x
        · simp only [if_pos g]
          split <;> linarith only [ba]
        simp only [if_neg g,mul_zero,add_zero,zero_add]
        split
        next m =>
          rw [mul_one,add_sub_cancel]
          simp only [m,Bool.toNat_true] at p
          have z : r + (next h t s k x).1.1.card ≤ (next h t s k x).2 := by
            by_cases y : r=0
            · have e : (next h t s k x).1.1.card ≤ s.1.card ∧ k ≤ (next h t s k x).2 := by
                unfold next
                dsimp only
                split_ifs <;> simp [card_erase_le]
              omega
            omega
          exact ih _ _ _ z
        next m =>
          rw [mul_zero,add_zero]
          simp only [Bool.eq_false_iff.mpr m,Bool.toNat_false] at p
          exact ih _ _ (r+1) (by omega)
def tries := prob h t (2^26) (f.top,∅) 26
theorem once : 1 - tries h t ≤ 1/2^272 := by
  have l := lower h t (2^26) (f.top,∅) 26 21 (by
    have := h.2.2.2;dsimp;omega)
  refine (sub_le_comm.mp l).trans ?_
  rw [allowance]
  have r : RetryBudget.R^(2^26) ≤ 1/2^389 :=
    (le_add_of_nonneg_right (pow_nonneg
      (by decide +kernel : 0 ≤ RetryBudget.D) 26)).trans RetryBudget.perRequest
  exact (add_le_add r le_rfl).trans (by decide +kernel)

theorem repeated (n : ℕ) (hn : n ≤ 2^41) :
    1-(tries h t)^n ≤ 1/2^231 := by
  have hp : 0 ≤ tries h t := nonnegative _ _ _ _ _
  have b := one_add_mul_le_pow (show -2 ≤ tries h t-1 by linarith only [hp]) n
  rw [show 1+(tries h t-1) = tries h t by ring] at b
  have z : (n : ℚ) ≤ 2^41 := by exact_mod_cast hn
  have c := mul_le_mul_of_nonneg_left (once h t) (Nat.cast_nonneg (α := ℚ) n)
  linarith only [z,c,b]
#print axioms repeated
end
end Short2755.Primary.RootGame.Alias29.External.Wide
