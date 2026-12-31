import RetainFastScore2752

namespace RetainPacked2752
open RetainBatch2752
set_option autoImplicit false

def openBool (b : Bool) (f : Bool → Nat) : Nat :=
  match b with
  | true => f true
  | false => f false

def cacheLane (u b k e l : Nat) (i j h : Bool) (t : Fin 4) :=
  withNat k fun x => withNat e fun y => withNat l fun z =>
  openBool i fun a => openBool j fun c =>
  directLane u b x y z a c h t

def cachedBill (u b k n : Nat) (i j : Bool) (V : Nat → Nat) (h : Bool) (t : Fin 4) :=
  if n ≤ 5 then
    add (fun e => pay (V e) (cacheLane u b k e (n-e) i j h t)) (n+1)
  else
    add (fun e => pay (V e) (matrix true u b e (n-e) i j h t.val)) (n+1) *
      stretch b k

def cachedRow (u b q n : Nat) (w : State) (i j : Bool) (V : Nat → Nat) :=
  emit q (w.k+n) w ((den u b)^(q-n) * (16*Alias29.FastRows.radix b)^(q-(w.k+n)))
    (cachedBill u b w.k n i j V)

def cachedSplit (u b q n : Nat) (w : State) (i j : Bool) (V : Nat → Nat) :=
  cachedRow u b q n w i j (fun e => V e % 2^590) ++
    scale (2^590) (cachedRow u b q n w i j (fun e => V e / 2^590))

def cachedVec (u b q : Nat) (a : Row) (V : Vec) : Batch Output :=
  if a.k+a.x+a.n ≤ q then
    if fitsVec V (2^590) (a.n+1) then
      cachedRow u b q a.n a.window a.inc a.seen V
    else if fitsVec V (2^1180-1) (a.n+1) then
      cachedSplit u b q a.n a.window a.inc a.seen V
    else
      concat (fun e => scale (V e) (cachedRow u b q a.n a.window a.inc a.seen (basis e)))
        (a.n+1)
  else []

def cachedRows (u b q : Nat) := bundle rowIndex 26 (cachedVec u b q)

def cachedMerged (u b q : Nat) (xs : Batch Output) (ys : Batch Entry) :=
  cachedRows u b q (expand (regularGood u b q) xs ++ expand (freshColumns q) ys) ++
    expand (regularRest u b q) xs

def cachedPlan (s : Config) : Plan Output :=
  ⟨stateIndex, 27, stageUnit s.u s.q, fun b xs =>
    cachedMerged s.u b s.q xs (youngList s.u b s.q (mass s (b-1)))⟩

theorem cacheLane_eq : cacheLane = directLane := by
  funext u b k e l i j h t
  have hn (n : Nat) (f : Nat → Nat) : withNat n f = f n := by cases n <;> rfl
  have hb (a : Bool) (f : Bool → Nat) : openBool a f = f a := by cases a <;> rfl
  simp only [cacheLane, hn, hb]

theorem cachedBill_eq : cachedBill = rowBill := by
  unfold cachedBill rowBill
  rw [cacheLane_eq]

theorem cachedRow_eq : cachedRow = emitRow := by
  unfold cachedRow emitRow
  rw [cachedBill_eq]

theorem cachedSplit_eq : cachedSplit = emitSplit := by
  unfold cachedSplit emitSplit
  rw [cachedRow_eq]

theorem cachedVec_eq : cachedVec = emitVec := by
  unfold cachedVec emitVec
  rw [cachedSplit_eq, cachedRow_eq]

theorem cachedRows_eq : cachedRows = renderRows := by
  unfold cachedRows renderRows
  rw [cachedVec_eq]

theorem cachedMerged_eq : cachedMerged = merged := by
  unfold cachedMerged merged
  rw [cachedRows_eq]

theorem cachedPlan_eq : cachedPlan = fastPlan := by
  unfold cachedPlan fastPlan
  rw [cachedMerged_eq]

end RetainPacked2752
