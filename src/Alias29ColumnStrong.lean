import Alias29ColumnClose
import Alias29HotRun
namespace Short2755.Primary.RootGame.Alias29.External.Next
open _root_.Alias29.Digest
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
section
section
open _root_.Alias29.Images.Hot
open CellChoice.Build.KeyTail
abbrev Marks := Fin 108098 × Fin 108098
def target (v : Marks) : Carry :=
  fun p _ _ _ _ => if p.2.2.2.val < 256 then v.1 else v.2

def blocked (d : Finset (Fin 412)) (c : Search.Cache) (x : Answer) : Prop :=
  (read x).1.2.2 ∈ c ∨ (read x).1.2.2.2 ∈ d
instance (d : Finset (Fin 412)) (c : Search.Cache) (x : Answer) :
    Decidable (blocked d c x) := by unfold blocked;infer_instance
def filterAt (v : Marks) (d : Finset (Fin 412)) (c : Search.Cache) : _root_.Alias29.Images.Hot.Filter :=
  ⟨v.1,v.2,fun r => decide (r ∈ d),fun r y => decide ((y,r) ∈ c)⟩
def probe (v : Marks) (d : Finset (Fin 412)) (c : Search.Cache) (x : Answer) :=
  check Search.bare (target v) x && !decide (blocked d c x)
theorem filter_eq (v : Marks) (d : Finset (Fin 412)) (c : Search.Cache) (x : Answer) :
    (filterAt v d c).pick x = probe v d c x := by
  unfold _root_.Alias29.Images.Hot.Filter.pick probe check blocked read
  by_cases h : good (limbs x)
  · simp only [dif_pos h,Search.anyPlace,true_and]
    generalize layout ⟨x,h⟩ = p
    simp only [_root_.Alias29.Images.Hot.Filter.eligible,_root_.Alias29.Images.Hot.Filter.target,
      filterAt,target,bne_iff_ne]
    have aux (m r : Fin 108098) (a b : Prop) [Decidable a] [Decidable b] :
        (if m ≠ r then false else if decide b then false else !decide a) =
          (decide (m = r) && !decide (a ∨ b)) := by
      by_cases e : m = r <;> by_cases l : b <;> simp [e,l]
    exact aux _ _ _ _
  · simp [h]

variable (v : Marks) {f : Failures} (h : usable f)
def liveAt (f : Failures) (x : Answer) :=
  let p := (read x).1
  p ∉ f.leaf ∧ p.2 ∉ f.branch ∧ p.2.2 ∉ f.suffix ∧ p.2.2.2 ∉ f.top

theorem wide (s : Wide.Cache) (ok : s.2 ⊆ f.suffix) (x : Answer) :
    Wide.good (Wide.data h) (target v) x ↔
      (filterAt v (f.top \ s.1) s.2).pick x ∧ liveAt f x := by
  rw [filter_eq]
  have l : (read x).1 ∈ (Wide.data h).s ↔ liveAt f x := by
    simp [Wide.data,Wide.ofFailures,Census.keep,liveAt]
  simp only [Wide.good,probe,Bool.and_eq_true,decide_eq_true_eq,l,Bool.not_eq_true',
    decide_eq_false_iff_not,blocked,Finset.mem_sdiff]
  exact ⟨fun g => ⟨⟨g.1,fun r => r.elim (fun e => g.2.2.2.1 (ok e)) (fun e => g.2.2.2.2 e.1)⟩,g.2⟩,
    fun g => ⟨g.1.1,g.2⟩⟩

theorem skip (s : Wide.Cache) (k : ℕ) (x : Answer)
    (m : (filterAt v (f.top \ s.1) s.2).pick x = false) :
    Wide.next h (target v) s k x = (s,k+1) := by
  rw [filter_eq,probe] at m
  unfold Wide.next
  dsimp only
  split
  · rfl
  next e =>
    have ne : ¬blocked (f.top \ s.1) s.2 x := e
    simp [ne] at m
    simp [Wide.miss,m]
#print axioms filter_eq
#print axioms wide
#print axioms skip
end

section
open _root_.Alias29.Images _root_.Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795
open CellChoice.Build.KeyTail ShrincsGolfCandidate.CodeW
theorem fullNext (n : Nat) (s : MachineState) (v : Marks) (d : Finset (Fin 412)) (c : Search.Cache)
    (hp : s.pc = initPC) (ht : Table s) (hc : At s 16775792 ro) (hm : Matches s (filterAt v d c))
    (pos : 0 < n) (he : (s.getReg .x18).toNat+n = (s.getReg .x19).toNat) :
    SimRun Sign.image s
      (scan (stream s) (fun a => probe v d c (answer a)) n (s.getReg .x18))
      (29+119*n) (Priced n s) := by
  have e := _root_.Alias29.Images.Hot.full n s (filterAt v d c) hp ht hc hm pos he
  simp only [filter_eq] at e
  exact e

variable (v : Marks) {f : Failures} (h : usable f)

def repair (f : Failures) (s : Wide.Cache) (x : Answer) : Wide.Cache :=
  let p := (read x).1
  if p ∈ f.leaf ∨ p.2 ∈ f.branch then s
  else if p.2.2 ∈ f.suffix then (s.1,insert p.2.2 s.2)
  else (s.1.erase p.2.2.2,s.2)

theorem repair_sub (s : Wide.Cache) (ok : s.2 ⊆ f.suffix) (x : Answer) :
    (repair f s x).2 ⊆ f.suffix := by
  unfold repair
  dsimp only
  split
  · exact ok
  split
  next e => exact Finset.insert_subset e ok
  · exact ok

theorem pay (s : Wide.Cache) (k : ℕ) (x : Answer)
    (m : (filterAt v (f.top \ s.1) s.2).pick x = true) (bad : ¬ liveAt f x) :
    Wide.next h (target v) s k x = (repair f s x,k) := by
  rw [filter_eq,probe,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at m
  unfold blocked at m
  unfold Wide.next repair
  dsimp only
  rw [if_neg m.2,Wide.miss,Wide.nonTop,m.1]
  unfold liveAt at bad
  generalize (read x).1 = p at *
  by_cases l : p ∈ f.leaf ∨ p.2 ∈ f.branch
  · rcases l with l|l <;> simp only [l,true_or,or_true,not_true_eq_false,false_and,and_false,
      decide_false,Bool.true_and,Bool.not_false,if_true]
  rw [if_neg l]
  push Not at l
  by_cases i : p.2.2 ∈ f.suffix
  · simp only [l.1,l.2,i,false_or,if_false,not_true_eq_false,false_and,and_false,decide_false,Bool.true_and,
      Bool.not_false,if_true]
  have top : p.2.2.2 ∈ f.top := by
    by_contra no
    exact bad ⟨l.1,l.2,i,no⟩
  have seen : p.2.2.2 ∈ s.1 := by
    by_contra no
    exact m.2 (.inr (Finset.mem_sdiff.mpr ⟨top,no⟩))
  simp only [l.1,l.2,i,false_or,if_false,seen,not_false_eq_true,true_and,decide_true,Bool.true_and,
    Bool.not_true,if_false,if_true,Bool.false_eq_true]
#print axioms pay
#print axioms fullNext
end

open CellChoice.Build.KeyTail ShrincsGolfCandidate.CodeW
variable (v : Marks) (f : Failures)
instance (x : Answer) : Decidable (liveAt f x) := by unfold liveAt; dsimp only; infer_instance

def trial (g : Answer → ℚ) : ℕ → Wide.Cache → ℕ → ℚ
  | 0,_,_ => 0
  | _+1,_,0 => 0
  | n+1,s,k+1 => umean Answer fun x =>
      if (filterAt v (f.top \ s.1) s.2).pick x then
        if liveAt f x then g x else trial g n (repair f s x) k
      else trial g n s (k+1)

variable {f} (h : usable f)
theorem trial_eq (g : Answer → ℚ) (n : ℕ) (s : Wide.Cache) (k : ℕ) (ok : s.2 ⊆ f.suffix) :
    trial v f g n s k = Wide.scan h (target v) g n s k := by
  induction n generalizing s k with
  | zero => rw [trial,Wide.scan]
  | succ n ih =>
    cases k with
    | zero => rw [trial,Wide.scan]
    | succ k =>
      rw [trial,Wide.scan]
      apply congrArg (umean Answer)
      funext x
      simp only [wide v h s ok]
      cases e : (filterAt v (f.top \ s.1) s.2).pick x with
      | false =>
        simp only [Bool.false_eq_true,false_and,if_false,zero_add,skip v h s k x e]
        exact ih _ _ ok
      | true =>
        simp only [true_and,if_true]
        by_cases a : liveAt f x
        · simp only [a,if_true,add_zero]
        simp only [a,if_false,zero_add,pay v h s k x e a]
        exact ih _ _ (repair_sub s ok x)

theorem paid (g : Answer → ℚ) (n : ℕ) (s : Wide.Cache) (k : ℕ) (ok : s.2 ⊆ f.suffix) :
    trial v f g n s k =
    Wide.prob h (target v) n s k * Wide.accepted h (target v) g := by
  rw [trial_eq v h _ _ _ _ ok,Wide.conditional]
#print axioms paid
end

open CellChoice.Build.KeyTail ShrincsGolfCandidate.CodeW Census
variable (v : Marks) {f : Failures} (h : strong f) (u : Key) (t : u.t = target v)
include t
theorem strong_pick (s : Search.Cache) (ok : s ⊆ f.suffix) (x : Answer) :
    check (strongKey u f h).m u.t x = true ↔
      (filterAt v (f.top \ ∅) s).pick x ∧ liveAt f x := by
  have j : usable f := ⟨h.1,le_trans h.2.1 (by decide),le_trans h.2.2.1 (by decide),
    le_trans h.2.2.2 (by decide)⟩
  rw [←wide v j (∅,s) ok, t]
  unfold Wide.good check read
  split
  · simp only [Bool.and_eq_true,decide_eq_true_eq,Search.anyPlace,true_and]
    simp only [strongKey,Mask.allowed,Wide.data,Wide.ofFailures]
    exact and_comm
  · simp

omit t in
theorem fix_cache (s : Search.Cache) (x : Answer) :
    (repair f (∅,s) x).1 = ∅ := by
  unfold repair
  dsimp only
  split
  · rfl
  split
  · rfl
  · exact Finset.erase_empty _

theorem cost (s : Search.Cache) (k : ℕ) (x : Answer) :
    Search.next (strongKey u f h) (Search.remember (strongKey u f h)) s k x =
      if (filterAt v (f.top \ ∅) s).pick x then ((repair f (∅,s) x).2,k) else (s,k+1) := by
  have no : f.top = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h.2.2.2)
  simp only [Search.next,Search.remember,strongKey,filter_eq,probe,blocked,no,t,
    Finset.sdiff_empty,Finset.notMem_empty,or_false]
  cases a : check Search.bare (target v) x with
  | false => simp
  | true =>
    by_cases b : (read x).1.2.2 ∈ s
    · simp [b]
    simp only [b,if_false,decide_false,Bool.not_false,Bool.true_and,if_true,repair]
    split <;> first | rfl | split <;> rfl

theorem strong_trial (g : Answer → ℚ) (n : ℕ) (s : Search.Cache) (k : ℕ) (ok : s ⊆ f.suffix) :
    trial v f g n (∅,s) k =
      Search.scan (strongKey u f h) (Search.remember (strongKey u f h)) g n s k := by
  induction n generalizing s k with
  | zero => rw [trial,Search.scan]
  | succ n ih =>
    cases k with
    | zero => rw [trial,Search.scan]
    | succ k =>
      rw [trial,Search.scan]
      apply congrArg (umean Answer)
      funext x
      have e := strong_pick v h u t s ok x
      change check _ (strongKey u f h).t x = true ↔ _ at e
      simp only [e,cost v h u t]
      cases m : (filterAt v (f.top \ ∅) s).pick x with
      | false =>
        simp only [Bool.false_eq_true,false_and,if_false,zero_add]
        exact ih _ _ ok
      | true =>
        simp only [true_and,if_true]
        by_cases a : liveAt f x
        · simp only [a,if_true,add_zero]
        simp only [a,if_false,zero_add]
        have eq := ih _ k (repair_sub (∅,s) ok x)
        have pair : (∅,(repair f (∅,s) x).2) = repair f (∅,s) x :=
          Prod.ext (fix_cache (f:=f) s x).symm rfl
        rw [pair] at eq
        exact eq
#print axioms strong_trial
end
end Short2755.Primary.RootGame.Alias29.External.Next
