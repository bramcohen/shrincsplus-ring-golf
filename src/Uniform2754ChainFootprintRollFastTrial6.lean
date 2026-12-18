import Uniform2754ChainFootprintRoll

/-! Shared transitions for the prefix proof. Weights of zero skip an
    absent price. For a nonzero term, form the product and add it to the
    partial sum in one case split. Index the successor page by the total
    number of arrivals and the surviving window fields, so every split
    at a given total requests the same continuation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Roll
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 20000000
set_option Elab.async false

def schedule (F : ℕ → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | j+1 =>
    let t := F j
    if t=0 then schedule F j else (t,j)::schedule F j

def fuse (a : Cell) (v : ℕ) (b : Cell) : Cell :=
  match a, b with
  | some p, some q => some (p+v*q)
  | _, _ => none

theorem fuse_eq (a : Cell) (v : ℕ) (b : Cell) (h : v ≠ 0) :
    fuse a v b = add a (times v b) := by
  rw [times, if_neg h]
  cases a <;> cases b <;> rfl

def applyList (S : Slots) : List (ℕ × ℕ) → Cell
  | [] => some 0
  | (v,j)::xs => fuse (applyList S xs) v (cellAt S j)

theorem add_zero (x : Cell) : add x (some 0) = x := by
  cases x <;> rfl

theorem applyList_eq (S : Slots) (F : ℕ → ℕ) (n : ℕ) :
    applyList S (schedule F n) =
      series (fun j => times (F j) (cellAt S j)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [schedule, series]
    by_cases h : F n = 0
    · rw [if_pos h, ih, h]
      exact (add_zero _).symm
    · rw [if_neg h, applyList, ih, fuse_eq _ _ _ h]

def took (A : Deck) (N k e l : ℕ) (i : Bool) (S : Slots) :=
  applyList S (schedule (_root_.Alias29.PairLite.flat (atCell A N k e l i)) ((k+(e+l)+1)*6))

theorem took_eq : took = contract := by
  funext A N k e l i S
  exact applyList_eq S _ _

def common (A : Deck) (N k e l : ℕ) (i : Bool) (S : Slots) :=
  put k fun k => put e fun e => put l fun l => flag i fun i => took A N k e l i S

theorem common_eq : common = contract := by
  funext A N k e l i S
  simp only [common, put_eq, flag_eq, took_eq]

def evalTerms (F : ℕ → ℕ) (W : ℕ → Cell) : ℕ → Cell
  | 0 => some 0
  | j+1 =>
    if F j = 0 then evalTerms F W j else fuse (evalTerms F W j) (F j) (W j)

theorem terms_eq (F : ℕ → ℕ) (W : ℕ → Cell) (m : ℕ) :
    evalTerms F W m = series (fun j => times (F j) (W j)) m := by
  induction m with
  | zero => rfl
  | succ j ih =>
    rw [evalTerms, series, ih]
    by_cases h : F j = 0
    · rw [if_pos h, h]
      exact (add_zero _).symm
    · rw [if_neg h, fuse_eq _ _ _ h]

theorem times_mul (a b : ℕ) (q : Cell) : times (a*b) q = times a (times b q) := by
  by_cases ha : a=0
  · subst a
    rw [Nat.zero_mul]
    rfl
  by_cases hb : b=0
  · subst b
    simp [times, ha]
  rw [times, if_neg (Nat.mul_ne_zero ha hb), times, if_neg ha, times, if_neg hb]
  cases q <;> simp [Nat.mul_assoc]

def batch (u b n k : ℕ) (L : List Packed.Pair) (cut stop : ℕ) (H : ℕ → ℕ → Cell) :=
  let start := min (n+1) cut
  let R := Packed.base L
  let Z := Packed.packed L n
  series (fun j => put (start+j) fun d =>
    times (den u b ^ (n-d)) (evalTerms (fun e =>
      ((Z/R^slot n d e)%R)*((16*Paths.radix b)^(n-(k+e+(d-e))))) (fun e => H e (d-e)) (d+1)))
    (min (n+1) stop-start)

theorem batch_eq : batch = segment := by
  funext u b n k L c stop H
  simp only [batch,segment,row,put_eq,terms_eq,times_mul]

section
variable (u b n N : ℕ) (A : Deck) (P : PartialPage)

def fine (w : Window) (i : Bool) (cut : ℕ) :=
  put w.k fun k => put w.y fun y => put w.z fun z =>
  put w.ty fun ty => put w.tz fun tz => put (n-k-w.x-y-z) fun old =>
  let L := Packed.cohort (den u b) 2 ty y ++ (Packed.cohort (den u b) 3 tz z ++
    List.replicate old (Packed.old u b))
  batch u b n k L 0 cut (fun e l =>
    put (k+(e+l)) fun m =>
    put w.x fun x => put (min w.y (n-x-m)) fun y =>
    put w.tx fun tx => put (if y=0 then 0 else w.ty) fun ty =>
      common A N k e l i (fun o a s => P.kept o ⟨s,m-s,x,y,a,tx,ty⟩))

def pool (k r : ℕ) (i : Bool) (cut : ℕ) :=
  put k fun k => put r fun r => put cut fun cut =>
  batch u b n k (Packed.pool u b n k r) (min (n+1) cut) (n+1) (fun e l =>
    put (k+(e+l)) fun m => common A N k e l i (fun o _ s => P.other o s (min (n-s) (r+(m-s)))))

end

def shared (u b n N : ℕ) (A : Deck) (C : Switches) (P : PartialPage) : PartialPage where
  kept i w := if w.k+w.x+w.y+w.z ≤ n then
    raiseValue (Packed.scale u b n 1)
      (add (fine u b n N A P w i (C b i w)) (pool u b n N A P w.k (w.x+w.y+w.z) i (C b i w)))
    else none
  other i k r := if k+r ≤ n then
    raiseValue (Packed.scale u b n 1) (pool u b n N A P k r i 0) else none

theorem shared_eq : shared = Higher.advance := by
  funext u b n N A C P
  simp only [shared, fine, pool, batch_eq, put_eq, common_eq, Higher.advance, detailCost, poolCost, move, Packed.detail]


variable (u n N : ℕ) (A : ℕ → Deck) (C : Switches) (b v : ℕ) (P : PartialPage)

def fast : ℕ → PartialPage
  | 0 => remember P
  | d+1 =>
    let j := b-(d+1)
    remember (pad (shared u j n N (A j) C
      (raisePage (fast d))) v)

theorem fast_eq (d : ℕ) : fast u n N A C b v P d = run u n N A C b v P d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [fast,run,ih,shared_eq]

#print axioms fast_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Roll
