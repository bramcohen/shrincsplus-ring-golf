import Uniform2752LargeFirstJoint

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Rank

def forcedRead {n : ℕ} (ys : Fin n → Digits) (t : Digits) (b : Fin 4 → Bool) :
    (f : Option (Fin 4)) → (Fin (must f) → Draw n) → Outcome
  | none, _ => ⟨univ,0,1⟩
  | some i, x =>
    let y := readDraw ys t b i.succ (x ⟨0,by simp [must]⟩)
    ⟨y.miss,y.carry.toNat,1⟩

theorem forced_read_eq {n : ℕ} (ys : Fin n → Digits) (t : Digits) (b : Fin 4 → Bool)
    (f : Option (Fin 4)) (p : Miss → ℕ → ℚ) :
    (∑ w, let u := forcedRead ys t b f w; p u.miss u.count) = forcedSum ys t b f p := by
  cases f with
  | none =>
    change (∑ _ : Fin 0 → Draw n, p univ 0) = p univ 0
    rw [Fintype.sum_unique]
  | some i =>
    let e : (Fin 1 → Draw n) ≃ Draw n :=
      ⟨fun w => w 0,fun x _ => x,fun w => by funext i; fin_cases i; rfl,fun _ => rfl⟩
    exact Equiv.sum_comp e (fun x =>
      let y := readDraw ys t b i.succ x
      p y.miss y.carry.toNat)

abbrev Samples (n : ℕ) (S : Miss) (f : Option (Fin 4)) (c m : ℕ) :=
  (Fin c → Draw n) × (Fin m → (↥S × Draw n)) × (Fin (must f) → Draw n)

def evaluate {n c m : ℕ} (ys : Fin n → Digits) (t : Digits) (b : Fin 4 → Bool)
    (S : Miss) (f : Option (Fin 4)) (x : Samples n S f c m) :=
  let u := readRuns (fun _ => readDraw ys t b 0) x.1
  let v := readRuns (fun _ => readArr ys t b S) x.2.1
  let w := forcedRead ys t b f x.2.2
  ((u.miss ∩ v.miss) ∩ w.miss,u.count+v.count+w.count)

theorem eval_eq {n : ℕ} (ys : Fin n → Digits) (t : Letter) (b : Fin 4 → Bool)
    (S : Miss) (f : Option (Fin 4)) (c m : ℕ) (p : Miss → ℕ → ℚ) :
    (∑ x : Samples n S f c m, let y := evaluate ys t.digits b S f x; p y.1 y.2) =
      rawRuns ys t b S f c m p := by
  rw [Fintype.sum_prod_type,rawRuns]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  dsimp only
  rw [← forced_read_eq]
  rfl

end Rank

namespace Rank

theorem read_congr {n : ℕ} {X Y : Type} (f : Fin n → X → Run) (g : Fin n → Y → Run)
    (x : Fin n → X) (y : Fin n → Y) (h : ∀ i, f i (x i) = g i (y i)) :
    readRuns f x = readRuns g y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readRuns,readRuns,h 0,ih (fun i => f i.succ) (fun i => g i.succ)
      (fun i => x i.succ) (fun i => y i.succ) (fun i => h i.succ)]

def extraDraw {L : Type} {n : ℕ} (d : L → Draw n) (a : L → Fin 4) :
    (f : Option L) → Fin (must (f.map a)) → Draw n
  | none => Fin.elim0
  | some l => fun _ => d l

end Rank

namespace Rank
open Contacts Paths Batch Ordering
open _root_.Alias29.Digest (Ticket)

variable {q c m : ℕ}

def recordDraw (k : Fin 3) (z : Fin 11) (r : Ticket) (a : Bucket q)
    (f : Option (Fin q)) (g : Fin c → Fin q) (v : Fin m → Fin q)
    (S : Miss) (times : Fin m → ↥S) :
    Samples (Paths.radix z.val) S (f.map (turn (SweepMatrix.active k a r z))) c m :=
  let d := fun l => drawOf k z (a l)
  ⟨fun i => d (g i),fun i => (times i,d (v i)),extraDraw d (turn (SweepMatrix.active k a r z)) f⟩

theorem record_eval (k : Fin 3) (z : Fin 11) (r : Ticket) (a : Bucket q)
    (f : Option (Fin q)) (hf : ∀ l, f = some l → l ∈ freshSet (SweepMatrix.active k a r z))
    (g : Fin c → Fin q) (ig : Function.Injective g) (eg : univ.image g = SweepMatrix.active k a r z 0)
    (v : Fin m → Fin q) (iv : Function.Injective v)
    (ev : univ.image v = Ordering.additional (freshSet (SweepMatrix.active k a r z)) f)
    (S : Miss) (times : Fin m → ↥S)
    (ht : ∀ i, (times i).val = turn (SweepMatrix.active k a r z) (v i)) :
    evaluate (digitsAt z) (ticketDigits z r) (dirs k z r) S (f.map (turn (SweepMatrix.active k a r z)))
      (recordDraw k z r a f g v S times) =
        (rawMask (unpaid k a r) z,(SweepMatrix.active k a r z 4).card) := by
  let d := fun l => drawOf k z (a l)
  let C := SweepMatrix.active k a r z
  let rd := readDraw (digitsAt z) (ticketDigits z r) (dirs k z r)
  have h : readRuns (fun _ => readArr (digitsAt z) (ticketDigits z r) (dirs k z r) S)
      (fun i => (times i,d (v i))) =
      readRuns (fun i => rd (turn C (v i)).succ) (fun i => d (v i)) := by
    refine read_congr _ _ _ _ fun i => ?_
    change rd (times i).val.succ (d (v i)) = _
    rw [ht]
  have w : forcedRead (digitsAt z) (ticketDigits z r) (dirs k z r)
      (f.map (turn C)) (extraDraw d (turn C) f) = chosenRun k z r a f := by
    cases f <;> rfl
  obtain ⟨hm,hc⟩ := physical_block k z r a f hf g ig eg v iv ev
  unfold evaluate recordDraw
  dsimp only
  rw [h,w]
  exact Prod.ext hm hc

end Rank

#print axioms Rank.eval_eq
#print axioms Rank.record_eval
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
