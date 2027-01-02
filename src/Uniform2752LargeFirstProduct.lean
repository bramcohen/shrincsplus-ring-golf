import Uniform2752LargeFirstRuns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false

namespace Rank

/-- The first differing bit on or after entry. The result 4 means survival. -/
def firstDiff (r : ℕ) : (n : ℕ) → ℕ → (Fin n → Bool) → ℕ
  | 0, s, _ => s
  | n+1, s, w => if r ≤ s ∧ w 0 = true then s else
    firstDiff r n (s+1) (fun i => w i.succ)

def diffSum (r : ℕ) (p : ℕ → ℚ) (n s : ℕ) :=
  ∑ w, p (firstDiff r n s w)

theorem diff_step (r : ℕ) (p : ℕ → ℚ) (n s : ℕ) :
    diffSum r p (n+1) s =
      (if r ≤ s then 2^n * p s else diffSum r p n (s+1)) + diffSum r p n (s+1) := by
  unfold diffSum
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool))
    (fun w => p (firstDiff r (n+1) s w)),Fintype.sum_prod_type,Fintype.sum_bool]
  by_cases a : r ≤ s <;>
    simp [firstDiff,Fin.consEquiv_apply,a,nsmul_eq_mul]

theorem diff_zero (r : ℕ) (p : ℕ → ℚ) (s : ℕ) :
    diffSum r p 0 s = p s := by
  simp [diffSum,firstDiff]

theorem diff_counts (r : Fin 5) (p : ℕ → ℚ) :
    diffSum r.val p 4 0 =
      2^r.val * p 4 + ∑ i : Fin 4,
        if r.val ≤ i.val then ((8 / 2^(i.val-r.val) : ℕ) : ℚ) * p i.val else 0 := by
  fin_cases r <;>
    norm_num [Fin.sum_univ_succ,diff_step,diff_zero] <;> ring

theorem diff_spec (r n s d : ℕ) (w : Fin n → Bool) (lo : s ≤ d) (hi : d ≤ s+n)
    (entry : r ≤ d)
    (hit : ∀ i : Fin n, r ≤ s+i.val → s+i.val ≤ d → (w i = true ↔ s+i.val = d)) :
    firstDiff r n s w = d := by
  induction n generalizing s with
  | zero => rw [firstDiff]; omega
  | succ n ih =>
    rw [firstDiff]
    split
    · next h =>
      have eq := (hit 0 (by simpa using h.1) (by simpa using lo)).mp h.2
      simpa using eq
    · next h =>
      have ne : s ≠ d := by
        intro e
        apply h
        exact ⟨by omega,(hit 0 (by simp;omega) (by simp;omega)).mpr (by simp [e])⟩
      refine ih _ _ (by omega) (by omega) ?_
      intro i he hd
      have eq : s+1+i.val = s+i.succ.val := by rw [Fin.val_succ]; omega
      rw [eq] at he hd ⊢
      exact hit i.succ he hd

def lookupRun (r : ℕ) (t y : Digits) (d : ℕ) :=
  if hd : d < 4 then stops r t y ⟨d,hd⟩ else stays r t y

def priceRun (p : Miss → Bool → ℚ) (x : Run) := p x.miss x.carry

theorem branch_sum (r : Fin 5) (t : Digits) (y : Letter) (p : Miss → Bool → ℚ) :
    (y.mult : ℚ) * diffSum r.val (fun d => priceRun p (lookupRun r.val t y.digits d)) 4 0 =
      ((branch r.val t y).map (fun x => (x.mult : ℚ) * priceRun p x)).sum := by
  have sm (u : ℕ) (d : Fin 4) : (stops u t y.digits d).mult = 8 / 2^(d.val-u) := rfl
  have ym (u : ℕ) : (stays u t y.digits).mult = 2^u := rfl
  rw [diff_counts]
  have fr : List.finRange 4 = [0,1,2,3] := by decide
  fin_cases r <;>
    simp [Fin.sum_univ_succ,branch,fr,lookupRun,priceRun,sm,ym] <;> ring

def relative (t : Fin 4 → Bool) : (Fin 4 → Bool) ≃ (Fin 4 → Bool) where
  toFun w i := xor (t i) (w i)
  invFun w i := xor (t i) (w i)
  left_inv w := by funext i; change xor (t i) (xor (t i) (w i)) = w i; cases t i <;> cases w i <;> rfl
  right_inv w := by funext i; change xor (t i) (xor (t i) (w i)) = w i; cases t i <;> cases w i <;> rfl

theorem relative_bit (t w : Fin 4 → Bool) (i : Fin 4) :
    relative t w i = true ↔ w i ≠ t i := by
  change xor (t i) (w i) = true ↔ _
  cases t i <;> cases w i <;> decide

theorem fixed_target (r : Fin 5) (t : Digits) (y : Letter) (p : Miss → Bool → ℚ)
    (b : Fin 4 → Bool) :
    (y.mult : ℚ) * (∑ w, priceRun p
      (lookupRun r.val t y.digits (firstDiff r.val 4 0 (relative b w)))) =
      ((branch r.val t y).map (fun x => (x.mult : ℚ) * priceRun p x)).sum := by
  rw [← branch_sum]
  exact congrArg ((y.mult : ℚ) * ·) (Equiv.sum_comp (relative b)
    (fun w => priceRun p (lookupRun r.val t y.digits (firstDiff r.val 4 0 w))))

theorem actual_diff (C B : ℕ → Prop) (r : ℕ) (hr : r ≤ 4) (start : C r)
    (before : ∀ i, i < r → ¬ C i)
    (single : ∀ i, r ≤ i → i < 4 → C (i+1) → C i)
    (step : ∀ i, C i → (B i ↔ C (i+1))) (t y : Digits) (w : Fin 4 → Bool)
    (hw : ∀ i, w i = true ↔ ¬ B i.val) :
    let x := lookupRun r t y (firstDiff r 4 0 w)
    x.miss = misses (fun i => C i.val) (fun i => B i.val) t y ∧
      (x.carry = true ↔ C 4) := by
  obtain ⟨d,rd,hd,live,same⟩ := classify C B r hr start before single step
  have hdif : firstDiff r 4 0 w = d := by
    refine diff_spec _ _ _ _ _ (by omega) (by omega) rd ?_
    intro i l h
    have hc : C i.val := (live _ (by omega)).mpr (by omega)
    rw [hw,same _ i.isLt hc]
    omega
  dsimp only
  rw [hdif,lookupRun]
  split
  · next e =>
    refine ⟨(stops_eq _ _ _ _ r ⟨d,e⟩ (fun a => live a.val (by omega))
      (fun a => same a.val a.isLt)).symm,?_⟩
    simp [stops,live 4 le_rfl,show ¬ 4 ≤ d by omega]
  · next e =>
    refine ⟨(stays_eq _ _ _ _ r (fun i => by rw [live _ (by omega)]; omega)
        (fun i hi => (same i.val i.isLt hi).mpr (by omega))).symm,?_⟩
    simp [stays,live 4 le_rfl,hr,show 4 ≤ d by omega]

end Rank
end
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false

namespace Rank

def evalRows (rs : List (List Run)) (p : Miss → ℕ → ℚ) :=
  ((outcomes rs).map (fun y => (y.mult : ℚ) * p y.miss y.count)).sum

def nextPrice (p : Miss → ℕ → ℚ) (a : Miss) (b : Bool) (D : Miss) (h : ℕ) :=
  p (a ∩ D) (b.toNat+h)

theorem attach_sum (ys : List Outcome) (x : Run) (p : Miss → ℕ → ℚ) :
    ((ys.map (attach x)).map (fun y => (y.mult : ℚ) * p y.miss y.count)).sum =
      (x.mult : ℚ) * (ys.map (fun y => (y.mult : ℚ) *
        nextPrice p x.miss x.carry y.miss y.count)).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons,ih,mul_add,attach,nextPrice,Nat.cast_mul,mul_assoc]

theorem eval_cons (r : List Run) (rs : List (List Run)) (p : Miss → ℕ → ℚ) :
    evalRows (r :: rs) p =
      (r.map (fun x => (x.mult : ℚ) * evalRows rs (nextPrice p x.miss x.carry))).sum := by
  unfold evalRows
  rw [outcomes]
  induction r with
  | nil => simp
  | cons x r ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,attach_sum,ih,List.map_cons,List.sum_cons]

variable {X : Type} [Fintype X]

def represents (r : List Run) (f : X → Run) :=
  ∀ p : Miss → Bool → ℚ, (∑ x, priceRun p (f x)) =
    (r.map fun x => (x.mult : ℚ) * priceRun p x).sum

def readRuns : {n : ℕ} → (Fin n → X → Run) → (Fin n → X) → Outcome
  | 0, _, _ => ⟨univ,0,1⟩
  | _+1, f, w => attach (f 0 (w 0)) (readRuns (fun i => f i.succ) (fun i => w i.succ))

theorem independent {n : ℕ} (r : Fin n → List Run) (f : Fin n → X → Run)
    (law : ∀ i, represents (r i) (f i)) (p : Miss → ℕ → ℚ) :
    (∑ w, p (readRuns f w).miss (readRuns f w).count) = evalRows (List.ofFn r) p := by
  induction n generalizing p with
  | zero => simp [readRuns,evalRows,outcomes]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => X))
      (fun w => p (readRuns f w).miss (readRuns f w).count),Fintype.sum_prod_type,
      List.ofFn_succ,eval_cons]
    refine Eq.trans ?_ (law 0 (fun a b => evalRows
        (List.ofFn fun i => r i.succ) (nextPrice p a b)))
    refine sum_congr rfl fun x _ => ?_
    simp only [Fin.consEquiv_apply,readRuns,Fin.cons_zero,Fin.cons_succ]
    exact ih _ _ (fun i => law i.succ) (nextPrice p (f 0 x).miss (f 0 x).carry)

theorem flat_sum {Y : Type} (ls : List Y) (g : Y → List Run) (p : Miss → Bool → ℚ) :
    ((ls.flatMap g).map (fun x => (x.mult : ℚ) * priceRun p x)).sum =
      (ls.map (fun y => ((g y).map (fun x => (x.mult : ℚ) * priceRun p x)).sum)).sum := by
  induction ls with
  | nil => simp
  | cons y ys ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

def readOne (r : Fin 5) (t y : Digits) (b w : Fin 4 → Bool) :=
  lookupRun r.val t y (firstDiff r.val 4 0 (relative b w))

theorem helper_law {n : ℕ} (ys : Fin n → Digits) (t : Digits)
    (b : Fin 4 → Bool) (r : Fin 5) :
    represents (helpers (List.ofFn fun i => ⟨ys i,1⟩) t r.val)
      (fun x : Fin n × (Fin 4 → Bool) => readOne r t (ys x.1) b x.2) := by
  intro p
  rw [Fintype.sum_prod_type,helpers,flat_sum,List.map_ofFn,List.sum_ofFn]
  refine sum_congr rfl fun i _ => ?_
  simpa only [Nat.cast_one,one_mul,Function.comp_apply,readOne] using
    fixed_target r t ⟨ys i,1⟩ p b

theorem mixed_law {Y : Type} [Fintype Y] (S : Finset Y)
    (r : Y → List Run) (f : Y → X → Run) (law : ∀ i, represents (r i) (f i)) :
    represents (S.toList.flatMap r) (fun x : ↥S × X => f x.1.val x.2) := by
  intro p
  rw [flat_sum,Fintype.sum_prod_type,← List.sum_toFinset _ S.nodup_toList,
    Finset.toList_toFinset]
  simp only [law _ p]
  exact Finset.sum_attach S (fun i => ((r i).map (fun x => (x.mult : ℚ) * priceRun p x)).sum)

theorem replicate_eq {n : ℕ} (r : List Run) (f : X → Run)
    (law : represents r f) (p : Miss → ℕ → ℚ) :
    (∑ w : Fin n → X, p (readRuns (fun _ => f) w).miss
      (readRuns (fun _ => f) w).count) = evalRows (List.replicate n r) p := by
  have e : List.ofFn (fun _ : Fin n => r) = List.replicate n r := by
    apply List.ext_getElem <;> simp
  rw [← e]
  exact independent (fun _ => r) (fun _ => f) (fun _ => law) p

theorem append_eval (rs ss : List (List Run)) (p : Miss → ℕ → ℚ) :
    evalRows (rs ++ ss) p = evalRows rs (fun D h =>
      evalRows ss (fun E k => p (D ∩ E) (h+k))) := by
  induction rs generalizing p with
  | nil => simp [evalRows,outcomes]
  | cons r rs ih =>
    rw [List.cons_append,eval_cons,eval_cons]
    apply congrArg List.sum
    refine List.map_congr_left fun x _ => ?_
    rw [ih]
    unfold nextPrice
    simp only [inter_assoc,Nat.add_assoc]

abbrev Draw (n : ℕ) := Fin n × (Fin 4 → Bool)

def readDraw {n : ℕ} (ys : Fin n → Digits) (t : Digits)
    (b : Fin 4 → Bool) (r : Fin 5) (x : Draw n) := readOne r t (ys x.1) b x.2

def helperBook {n : ℕ} (ys : Fin n → Digits) : List Letter := List.ofFn fun i => ⟨ys i,1⟩

def readArr {n : ℕ} (ys : Fin n → Digits) (t : Digits)
    (b : Fin 4 → Bool) (S : Miss) (x : ↥S × Draw n) :=
  readDraw ys t b x.1.val.succ x.2

theorem arrival_law {n : ℕ} (ys : Fin n → Digits) (t : Digits)
    (b : Fin 4 → Bool) (S : Miss) :
    represents (S.toList.flatMap fun a => helpers (helperBook ys) t (a.val+1))
      (readArr ys t b S) :=
  mixed_law S (fun a => helpers (helperBook ys) t (a.val+1))
    (fun a => readDraw ys t b a.succ) (fun a => helper_law ys t b a.succ)

def forcedSum {n : ℕ} (ys : Fin n → Digits) (t : Digits) (b : Fin 4 → Bool)
    (f : Option (Fin 4)) (p : Miss → ℕ → ℚ) :=
  match f with
  | none => p univ 0
  | some i => ∑ x, let a := readDraw ys t b i.succ x; p a.miss a.carry.toNat

theorem forced_eq {n : ℕ} (ys : Fin n → Digits) (t : Digits) (b : Fin 4 → Bool)
    (f : Option (Fin 4)) (p : Miss → ℕ → ℚ) :
    evalRows (f.toList.map (fun a => helpers (helperBook ys) t (a.val+1))) p =
      forcedSum ys t b f p := by
  cases f with
  | none => simp [evalRows,outcomes,forcedSum]
  | some i =>
    simp only [Option.toList_some,List.map_cons,List.map_nil,eval_cons]
    have h := helper_law ys t b i.succ (fun D a => p D a.toNat)
    simpa [forcedSum,readDraw,helperBook,priceRun,evalRows,nextPrice,outcomes] using h.symm

def rawRuns {n : ℕ} (ys : Fin n → Digits) (t : Letter) (b : Fin 4 → Bool)
    (S : Miss) (f : Option (Fin 4)) (c m : ℕ) (p : Miss → ℕ → ℚ) :=
  ∑ u : Fin c → Draw n, ∑ v : Fin m → (↥S × Draw n),
    let a := readRuns (fun _ => readDraw ys t.digits b 0) u
    let d := readRuns (fun _ => readArr ys t.digits b S) v
    forcedSum ys t.digits b f (fun E k => p ((a.miss ∩ d.miss) ∩ E) (a.count+d.count+k))

theorem block_eval {n : ℕ} (ys : Fin n → Digits) (t : Letter) (b : Fin 4 → Bool)
    (S : Miss) (f : Option (Fin 4)) (c m : ℕ) (p : Miss → ℕ → ℚ) :
    evalRows (blocks (helperBook ys) S f c m t).runs p = rawRuns ys t b S f c m p := by
  have zero : represents (helpers (helperBook ys) t.digits 0) (readDraw ys t.digits b 0) :=
    helper_law ys t.digits b 0
  unfold rawRuns
  simp only [blocks]
  rw [append_eval,append_eval,← replicate_eq _ _ zero]
  refine sum_congr rfl fun u _ => ?_
  rw [← replicate_eq _ _ (arrival_law ys t.digits b S)]
  refine sum_congr rfl fun v _ => ?_
  rw [forced_eq ys t.digits b]

def evalBook (ts : List Target) (p : Miss → ℕ → ℚ) :=
  ((population ts).map (fun y => (y.mult : ℚ) * p y.miss y.count)).sum

theorem eval_scaled (ys : List Outcome) (c : ℕ) (p : Miss → ℕ → ℚ) :
    ((ys.map (scaled c)).map (fun y => (y.mult : ℚ) * p y.miss y.count)).sum =
    (c : ℚ) * (ys.map (fun y => (y.mult : ℚ) * p y.miss y.count)).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons,ih,scaled,mul_add,Nat.cast_mul,mul_assoc]

theorem book_sum (ts : List Target) (p : Miss → ℕ → ℚ) :
    evalBook ts p = (ts.map fun t => (t.mult : ℚ) * evalRows t.runs p).sum := by
  unfold evalBook population
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,eval_scaled,ih,List.map_cons,List.sum_cons]
    rfl

theorem eval_target {n : ℕ} (ys : Fin n → Digits) (b : Fin 4 → Bool)
    (S : Miss) (f : Option (Fin 4)) (c m : ℕ) (p : Miss → ℕ → ℚ) :
    evalBook ((helperBook ys).map (blocks (helperBook ys) S f c m)) p =
      ∑ i, rawRuns ys ⟨ys i,1⟩ b S f c m p := by
  rw [book_sum,List.map_map]
  unfold helperBook
  rw [List.map_ofFn,List.sum_ofFn]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  rw [← block_eval]
  simp [blocks,helperBook]

theorem indexed_eval (ys : List Outcome) (h : ℕ) (p : Miss → ℚ) :
    (ys.map (fun y => (y.mult : ℚ) * (if y.count = h then p y.miss else 0))).sum =
      ∑ x, (massAt ys h x : ℚ) * p (ys.get x).miss := by
  rw [← List.sum_ofFn]
  let g := fun y : Outcome => (y.mult : ℚ) * (if y.count = h then p y.miss else 0)
  have e : (fun x => (massAt ys h x : ℚ) * p (ys.get x).miss) = g ∘ ys.get := by
    funext x
    by_cases hx : (ys.get x).count = h <;> simp [massAt,hx,g]
  rw [e,← List.map_ofFn,List.ofFn_get]

theorem raw_eq {n : ℕ} (ys : Fin n → Digits) (b : Fin 4 → Bool)
    (S : Miss) (f : Option (Fin 4)) (c m h : ℕ) (p : Miss → ℚ) :
    let zs := population ((helperBook ys).map (blocks (helperBook ys) S f c m))
    (∑ i, rawRuns ys ⟨ys i,1⟩ b S f c m (fun D k => if k = h then p D else 0)) =
      ∑ x, (massAt zs h x : ℚ) * p (zs.get x).miss := by
  dsimp only
  rw [← eval_target]
  exact indexed_eval _ h p

end Rank
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
