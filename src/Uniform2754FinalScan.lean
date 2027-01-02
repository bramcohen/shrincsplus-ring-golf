import Uniform2754FinalCases
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
section
section
theorem barePrice : odds Search.bare = Draw2754.acceptance := by
  rw [Draw2754.odds_scale,_root_.Short2755.Primary.RootGame.Alias29.External.Search.fullPrice,Draw2754.full_mass]
variable (a : SetData) (t : Carry)
def good (x : Answer) := Draw2754.check Search.bare t x && decide ((Draw2754.read x).1 ∈ a.s)
def freq := odds Search.bare * ((size a.s:ℚ)/(29*(Z:ℚ)))
theorem freq_pos : 0 < freq a := mul_pos (Draw2754.pos _) (div_pos (sizePos a) (by decide +kernel))
theorem freq_hi : freq a ≤ Draw2754.acceptance := by
  unfold freq
  have e := div_le_one_of_le₀ (limits a).2 (by decide +kernel)
  exact (mul_le_of_le_one_right (Draw2754.pos _).le e).trans_eq barePrice

theorem draw (f : Place → Ticket → ℚ) :
    umean Answer (fun x => if good a t x then f (Draw2754.read x).1 (Draw2754.read x).2 else 0) =
      freq a * visit a f := by
  let g := fun (j : Place) (x : Ticket) => if j ∈ a.s then f j x else (0:ℚ)
  have e : (fun x => if good a t x then f (Draw2754.read x).1 (Draw2754.read x).2 else 0) =
      oneDraw Search.bare t g := by
    rw [←Draw2754.draw]
    funext x
    simp only [good,Bool.and_eq_true,decide_eq_true_eq,g,ite_and]
  rw [e,exactDraw,freq,mul_assoc,visit]
  apply congrArg (odds Search.bare * ·)
  rw [Law.ev,Law.ev,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [rate0]
  change _ = _ * (((if j ∈ a.s then _root_.Alias29.rawMass j else 0:ℕ):ℚ) / size a.s * _)
  by_cases h : j ∈ a.s
  · simp only [g,if_pos h]
    have ne := (sizePos a).ne'
    field_simp
  · simp only [g,if_neg h,umean_const,Nat.cast_zero,zero_div,mul_zero,zero_mul]
theorem freq_eq :
    umean Answer (fun x => if good a t x then 1 else 0) = freq a := by
  rw [draw a t (fun _ _ => 1),visit]
  simp only [umean_const,RootGame.const,mul_one]
def live := univ.filter (fun x => good a t x = true)
end
variable {f : Failures} (h : usable f) (t : Carry)
def miss (x : Answer) := Draw2754.check Search.bare t x && !(good (lowerData h) t x)
theorem nonTop (x : Answer) : good (lowerData h) t x =
    (Draw2754.check Search.bare t x && decide ((Draw2754.read x).1 ∉ f.leaf ∧ (Draw2754.read x).1.2 ∉ f.branch ∧
      (Draw2754.read x).1.2.2 ∉ f.suffix)) := by
  simp [good,lowerData,ofFailures,Census.keep,lite,not_or]
theorem advance : 1/120000 ≤ freq (data h) ∧
    odds Search.bare - freq (lowerData h) ≤ freq (data h) * tilt := by
  have min : 1/120000 ≤ freq (data h) := by
    unfold freq
    rw [barePrice]
    exact le_trans (by decide +kernel) (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (limits (data h)).1 (by decide +kernel)) (by decide +kernel))
  refine ⟨min,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right min (by decide +kernel : 0 ≤ tilt))
  unfold freq
  rw [barePrice]
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr (lower_size h)) (by decide +kernel))
    (by decide +kernel)) _) (by decide +kernel)

theorem missMean :
    umean Answer (fun x => if miss h t x then 1 else 0) =
    odds Search.bare - freq (lowerData h) := by
  refine Eq.trans (umean_congr (g:=fun x =>
    (if Draw2754.check Search.bare t x then (1:ℚ) else 0) + (-1)*(if good (lowerData h) t x then 1 else 0)) ?_) ?_
  · intro x
    cases e : Draw2754.check Search.bare t x <;> simp [miss,good,e] <;> split <;> norm_num
  rw [umean_add,umean_mul_left,Draw2754.unit,freq_eq]
  ring

#print axioms advance
#print axioms missMean
end

variable {f : Failures} (h : usable f) (t : Carry)
abbrev Cache := Finset (Fin 412) × Search.Cache
def next (s : Cache) (k : ℕ) (x : Answer) : Cache × ℕ :=
  let p := (Draw2754.read x).1
  if p.2.2 ∈ s.2 ∨ p.2.2.2 ∈ f.top \ s.1 then (s,k+1)
  else if miss h t x then
    ((s.1,if p ∈ f.leaf ∨ p.2 ∈ f.branch then s.2 else insert p.2.2 s.2),k)
  else if Draw2754.check Search.bare t x && decide (p.2.2.2 ∈ s.1) then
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
    (freq_hi _).trans_eq barePrice.symm))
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
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
