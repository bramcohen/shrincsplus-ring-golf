import Alias29ContactsCuts
namespace Short2755.Primary.RootGame.Alias29.FastPairs
open PhysicalRanks Contacts Contacts.Masks
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

def shape (s t l r : Bool) (i : Fin 4) := if i=0 then s else if i=1 then t else if i=2 then l else r

def lane (u v : Bool) (m : Mask) (d : Site) (h g : Bool) :=
  (cuts ⟨d,h,g,word 0⟩ ⟨0,u,v,word 0⟩ m).index

def four (u v : Bool) (m : Mask) (d : Site) :=
  [lane u v m d false false,lane u v m d false true,lane u v m d true false,lane u v m d true true]
def sides (u v : Bool) (m : Mask) :=
  (four u v m 0, [1536,1024,512,1537,1025,513].flatMap (four u v m))

def sideCount (q : Nat → Nat) (l : List Nat) := (l.map q).sum
def applyRow (q : Nat → Nat) (f : Nat → Nat → Int) (u v : Bool) (m : Mask) :=
  f (sideCount q (sides u v m).1) (sideCount q (sides u v m).2)

def evalHist (q : Nat → Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | k, c :: rs => c * q k + evalHist q (k + 1) rs

def addAt : Nat → List Nat → List Nat
  | _, [] => []
  | 0, c :: rs => (c + 1) :: rs
  | n + 1, c :: rs => c :: addAt n rs

def buildHist (xs : List Nat) : List Nat :=
  xs.foldl (fun h x => if x < 10 then addAt x h else h) (List.replicate 10 0)

private theorem length_addAt : ∀ (x : Nat) (h : List Nat), (addAt x h).length = h.length
  | _, [] => rfl
  | 0, _ :: _ => rfl
  | n + 1, _ :: rs => by simp [addAt, length_addAt n rs]

private theorem evalHist_addAt (q : Nat → Nat) :
    ∀ (k x : Nat) (h : List Nat), x < h.length →
      evalHist q k (addAt x h) = q (k + x) + evalHist q k h
  | _, _, [], hx => by simp at hx
  | k, 0, c :: rs, _ => by simp only [addAt, evalHist, Nat.add_zero]; omega
  | k, x + 1, c :: rs, hx => by
      simp only [addAt, evalHist, List.length_cons] at hx ⊢
      rw [evalHist_addAt q (k + 1) x rs (by omega), show k + 1 + x = k + (x + 1) by omega]
      omega

private theorem evalHist_foldl (q : Nat → Nat) (z : q 16 = 0) :
    ∀ (xs h : List Nat), h.length = 10 → xs.all (fun x => x < 10 || x == 16) = true →
      evalHist q 0 (xs.foldl (fun h x => if x < 10 then addAt x h else h) h) =
        sideCount q xs + evalHist q 0 h
  | [], h, _, _ => by simp [sideCount]
  | x :: xs, h, hl, hall => by
      simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
      simp only [List.foldl_cons, sideCount, List.map_cons, List.sum_cons]
      split_ifs with hx
      · rw [evalHist_foldl q z xs (addAt x h) (by rw [length_addAt, hl]) hall.2,
            evalHist_addAt q 0 x h (by omega), Nat.zero_add]
        omega
      · have hx16 : x = 16 := hall.1.resolve_left hx
        rw [evalHist_foldl q z xs h hl hall.2, hx16, z, Nat.zero_add]

theorem sideCount_eq_hist (q : Nat → Nat) (z : q 16 = 0) (xs h : List Nat)
    (ok : (xs.all (fun x => x < 10 || x == 16) && (buildHist xs == h)) = true) :
    sideCount q xs = evalHist q 0 h := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  have e := evalHist_foldl q z xs (List.replicate 10 0) (by decide) ok.1
  change evalHist q 0 (buildHist xs) = _ at e
  rw [ok.2] at e
  have hz : evalHist q 0 (List.replicate 10 0) = 0 := by simp [List.replicate, evalHist]
  omega

private theorem rowEq {q : Nat → Nat} {f : Nat → Nat → Int} {u v : Bool} {m : Mask}
    {a b : Nat} (z : q 16 = 0) (h1 h2 : List Nat)
    (ok : ((sides u v m).1.all (fun x => x < 10 || x == 16) && (buildHist (sides u v m).1 == h1) &&
           (sides u v m).2.all (fun x => x < 10 || x == 16) && (buildHist (sides u v m).2 == h2)) = true)
    (ea : evalHist q 0 h1 = a) (eb : evalHist q 0 h2 = b) :
    applyRow q f u v m = f a b := by
  simp only [Bool.and_eq_true] at ok
  rw [applyRow,
      sideCount_eq_hist q z _ h1 (by simp [ok.1.1]),
      sideCount_eq_hist q z _ h2 (by simp [ok.1.2, ok.2]), ea, eb]

theorem c0_0 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape false false false false) = f (4 * q 0) (24 * q 0) :=
  rowEq z [4,0,0,0,0,0,0,0,0,0] [24,0,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c0_1 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape true false false false) = f (2 * q 0 + 1 * q 2) (18 * q 0 + 3 * q 2) :=
  rowEq z [2,0,1,0,0,0,0,0,0,0] [18,0,3,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c0_2 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape false true false false) = f (2 * q 0 + 1 * q 4 + 1 * q 8) (18 * q 0 + 3 * q 4 + 3 * q 8) :=
  rowEq z [2,0,0,0,1,0,0,0,1,0] [18,0,0,0,3,0,0,0,3,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c0_3 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape true true false false) = f (2 * q 0 + 1 * q 6) (14 * q 0 + 2 * q 2 + 2 * q 4 + 1 * q 6 + 2 * q 8) :=
  rowEq z [2,0,0,0,0,0,1,0,0,0] [14,0,2,0,2,0,1,0,2,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c0_4 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape false false true false) = f (2 * q 1) (16 * q 0 + 2 * q 1) :=
  rowEq z [0,2,0,0,0,0,0,0,0,0] [16,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c0_5 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape true false true false) = f (1 * q 3) (14 * q 0 + 2 * q 1 + 1 * q 2) :=
  rowEq z [0,0,0,1,0,0,0,0,0,0] [14,2,1,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c0_6 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape false true true false) = f (1 * q 5 + 1 * q 9) (10 * q 0 + 2 * q 1 + 3 * q 4 + 3 * q 8) :=
  rowEq z [0,0,0,0,0,1,0,0,0,1] [10,2,0,0,3,0,0,0,3,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c0_7 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape true true true false) = f (1 * q 7) (10 * q 0 + 2 * q 1 + 2 * q 4 + 1 * q 6 + 2 * q 8) :=
  rowEq z [0,0,0,0,0,0,0,1,0,0] [10,2,0,0,2,0,1,0,2,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c0_8 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape false false false true) = f (2 * q 1) (16 * q 0 + 2 * q 1) :=
  rowEq z [0,2,0,0,0,0,0,0,0,0] [16,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c0_9 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape true false false true) = f (1 * q 3) (10 * q 0 + 2 * q 1 + 3 * q 2) :=
  rowEq z [0,0,0,1,0,0,0,0,0,0] [10,2,3,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c0_10 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape false true false true) = f (1 * q 5 + 1 * q 9) (10 * q 0 + 2 * q 1 + 3 * q 4 + 3 * q 8) :=
  rowEq z [0,0,0,0,0,1,0,0,0,1] [10,2,0,0,3,0,0,0,3,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c0_11 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape true true false true) = f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 2 + 2 * q 4 + 1 * q 6 + 2 * q 8) :=
  rowEq z [0,0,0,0,0,0,0,1,0,0] [6,2,2,0,2,0,1,0,2,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c0_12 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape false false true true) = f (2 * q 1) (12 * q 0 + 2 * q 1) :=
  rowEq z [0,2,0,0,0,0,0,0,0,0] [12,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c0_13 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape true false true true) = f (1 * q 3) (10 * q 0 + 2 * q 1 + 1 * q 2) :=
  rowEq z [0,0,0,1,0,0,0,0,0,0] [10,2,1,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c0_14 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape false true true true) = f (1 * q 5 + 1 * q 9) (6 * q 0 + 2 * q 1 + 3 * q 4 + 3 * q 8) :=
  rowEq z [0,0,0,0,0,1,0,0,0,1] [6,2,0,0,3,0,0,0,3,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c0_15 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape true true true true) = f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 4 + 1 * q 6 + 2 * q 8) :=
  rowEq z [0,0,0,0,0,0,0,1,0,0] [6,2,0,0,2,0,1,0,2,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c1_0 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape false false false false) = f (4 * q 0) (24 * q 0) :=
  rowEq z [4,0,0,0,0,0,0,0,0,0] [24,0,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c1_1 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape true false false false) = f (2 * q 0 + 1 * q 2) (18 * q 0 + 3 * q 2) :=
  rowEq z [2,0,1,0,0,0,0,0,0,0] [18,0,3,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c1_2 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape false true false false) = f (2 * q 0 + 1 * q 4 + 1 * q 8) (18 * q 0 + 3 * q 4 + 3 * q 8) :=
  rowEq z [2,0,0,0,1,0,0,0,1,0] [18,0,0,0,3,0,0,0,3,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c1_3 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape true true false false) = f (2 * q 0 + 1 * q 6) (14 * q 0 + 2 * q 2 + 2 * q 4 + 1 * q 6 + 2 * q 8) :=
  rowEq z [2,0,0,0,0,0,1,0,0,0] [14,0,2,0,2,0,1,0,2,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c1_4 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape false false true false) = f (2 * q 1) (16 * q 0 + 2 * q 1) :=
  rowEq z [0,2,0,0,0,0,0,0,0,0] [16,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c1_5 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape true false true false) = f (1 * q 3) (10 * q 0 + 2 * q 1 + 3 * q 2) :=
  rowEq z [0,0,0,1,0,0,0,0,0,0] [10,2,3,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c1_6 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape false true true false) = f (1 * q 5 + 1 * q 9) (14 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) :=
  rowEq z [0,0,0,0,0,1,0,0,0,1] [14,2,0,0,1,0,0,0,1,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c1_7 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape true true true false) = f (1 * q 7) (10 * q 0 + 2 * q 1 + 2 * q 2 + 1 * q 6) :=
  rowEq z [0,0,0,0,0,0,0,1,0,0] [10,2,2,0,0,0,1,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c1_8 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape false false false true) = f (2 * q 1) (16 * q 0 + 2 * q 1) :=
  rowEq z [0,2,0,0,0,0,0,0,0,0] [16,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c1_9 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape true false false true) = f (1 * q 3) (10 * q 0 + 2 * q 1 + 3 * q 2) :=
  rowEq z [0,0,0,1,0,0,0,0,0,0] [10,2,3,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c1_10 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape false true false true) = f (1 * q 5 + 1 * q 9) (10 * q 0 + 2 * q 1 + 3 * q 4 + 3 * q 8) :=
  rowEq z [0,0,0,0,0,1,0,0,0,1] [10,2,0,0,3,0,0,0,3,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c1_11 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape true true false true) = f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 2 + 2 * q 4 + 1 * q 6 + 2 * q 8) :=
  rowEq z [0,0,0,0,0,0,0,1,0,0] [6,2,2,0,2,0,1,0,2,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c1_12 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape false false true true) = f (2 * q 1) (12 * q 0 + 2 * q 1) :=
  rowEq z [0,2,0,0,0,0,0,0,0,0] [12,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c1_13 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape true false true true) = f (1 * q 3) (6 * q 0 + 2 * q 1 + 3 * q 2) :=
  rowEq z [0,0,0,1,0,0,0,0,0,0] [6,2,3,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c1_14 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape false true true true) = f (1 * q 5 + 1 * q 9) (10 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) :=
  rowEq z [0,0,0,0,0,1,0,0,0,1] [10,2,0,0,1,0,0,0,1,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c1_15 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape true true true true) = f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 2 + 1 * q 6) :=
  rowEq z [0,0,0,0,0,0,0,1,0,0] [6,2,2,0,0,0,1,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c2_0 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape false false false false) = f (4 * q 0) (24 * q 0) :=
  rowEq z [4,0,0,0,0,0,0,0,0,0] [24,0,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c2_1 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape true false false false) = f (2 * q 0 + 1 * q 2) (18 * q 0 + 3 * q 2) :=
  rowEq z [2,0,1,0,0,0,0,0,0,0] [18,0,3,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c2_2 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape false true false false) = f (2 * q 0 + 1 * q 4 + 1 * q 8) (18 * q 0 + 3 * q 4 + 3 * q 8) :=
  rowEq z [2,0,0,0,1,0,0,0,1,0] [18,0,0,0,3,0,0,0,3,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c2_3 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape true true false false) = f (2 * q 0 + 1 * q 6) (14 * q 0 + 2 * q 2 + 2 * q 4 + 1 * q 6 + 2 * q 8) :=
  rowEq z [2,0,0,0,0,0,1,0,0,0] [14,0,2,0,2,0,1,0,2,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c2_4 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape false false true false) = f (2 * q 1) (16 * q 0 + 2 * q 1) :=
  rowEq z [0,2,0,0,0,0,0,0,0,0] [16,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c2_5 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape true false true false) = f (1 * q 3) (10 * q 0 + 2 * q 1 + 3 * q 2) :=
  rowEq z [0,0,0,1,0,0,0,0,0,0] [10,2,3,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c2_6 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape false true true false) = f (1 * q 5 + 1 * q 9) (10 * q 0 + 2 * q 1 + 3 * q 4 + 3 * q 8) :=
  rowEq z [0,0,0,0,0,1,0,0,0,1] [10,2,0,0,3,0,0,0,3,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c2_7 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape true true true false) = f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 2 + 2 * q 4 + 1 * q 6 + 2 * q 8) :=
  rowEq z [0,0,0,0,0,0,0,1,0,0] [6,2,2,0,2,0,1,0,2,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c2_8 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape false false false true) = f (2 * q 1) (16 * q 0 + 2 * q 1) :=
  rowEq z [0,2,0,0,0,0,0,0,0,0] [16,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c2_9 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape true false false true) = f (1 * q 3) (10 * q 0 + 2 * q 1 + 3 * q 2) :=
  rowEq z [0,0,0,1,0,0,0,0,0,0] [10,2,3,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c2_10 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape false true false true) = f (1 * q 5 + 1 * q 9) (14 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) :=
  rowEq z [0,0,0,0,0,1,0,0,0,1] [14,2,0,0,1,0,0,0,1,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c2_11 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape true true false true) = f (1 * q 7) (10 * q 0 + 2 * q 1 + 2 * q 2 + 1 * q 6) :=
  rowEq z [0,0,0,0,0,0,0,1,0,0] [10,2,2,0,0,0,1,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c2_12 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape false false true true) = f (2 * q 1) (12 * q 0 + 2 * q 1) :=
  rowEq z [0,2,0,0,0,0,0,0,0,0] [12,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c2_13 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape true false true true) = f (1 * q 3) (6 * q 0 + 2 * q 1 + 3 * q 2) :=
  rowEq z [0,0,0,1,0,0,0,0,0,0] [6,2,3,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c2_14 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape false true true true) = f (1 * q 5 + 1 * q 9) (10 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) :=
  rowEq z [0,0,0,0,0,1,0,0,0,1] [10,2,0,0,1,0,0,0,1,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c2_15 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape true true true true) = f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 2 + 1 * q 6) :=
  rowEq z [0,0,0,0,0,0,0,1,0,0] [6,2,2,0,0,0,1,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c3_0 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape false false false false) = f (4 * q 0) (24 * q 0) :=
  rowEq z [4,0,0,0,0,0,0,0,0,0] [24,0,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c3_1 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape true false false false) = f (2 * q 0 + 1 * q 2) (18 * q 0 + 3 * q 2) :=
  rowEq z [2,0,1,0,0,0,0,0,0,0] [18,0,3,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c3_2 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape false true false false) = f (2 * q 0 + 1 * q 4 + 1 * q 8) (18 * q 0 + 3 * q 4 + 3 * q 8) :=
  rowEq z [2,0,0,0,1,0,0,0,1,0] [18,0,0,0,3,0,0,0,3,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c3_3 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape true true false false) = f (2 * q 0 + 1 * q 6) (14 * q 0 + 2 * q 2 + 2 * q 4 + 1 * q 6 + 2 * q 8) :=
  rowEq z [2,0,0,0,0,0,1,0,0,0] [14,0,2,0,2,0,1,0,2,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c3_4 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape false false true false) = f (2 * q 1) (16 * q 0 + 2 * q 1) :=
  rowEq z [0,2,0,0,0,0,0,0,0,0] [16,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c3_5 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape true false true false) = f (1 * q 3) (10 * q 0 + 2 * q 1 + 3 * q 2) :=
  rowEq z [0,0,0,1,0,0,0,0,0,0] [10,2,3,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c3_6 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape false true true false) = f (1 * q 5 + 1 * q 9) (10 * q 0 + 2 * q 1 + 3 * q 4 + 3 * q 8) :=
  rowEq z [0,0,0,0,0,1,0,0,0,1] [10,2,0,0,3,0,0,0,3,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c3_7 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape true true true false) = f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 2 + 2 * q 4 + 1 * q 6 + 2 * q 8) :=
  rowEq z [0,0,0,0,0,0,0,1,0,0] [6,2,2,0,2,0,1,0,2,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c3_8 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape false false false true) = f (2 * q 1) (16 * q 0 + 2 * q 1) :=
  rowEq z [0,2,0,0,0,0,0,0,0,0] [16,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c3_9 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape true false false true) = f (1 * q 3) (14 * q 0 + 2 * q 1 + 1 * q 2) :=
  rowEq z [0,0,0,1,0,0,0,0,0,0] [14,2,1,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c3_10 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape false true false true) = f (1 * q 5 + 1 * q 9) (10 * q 0 + 2 * q 1 + 3 * q 4 + 3 * q 8) :=
  rowEq z [0,0,0,0,0,1,0,0,0,1] [10,2,0,0,3,0,0,0,3,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c3_11 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape true true false true) = f (1 * q 7) (10 * q 0 + 2 * q 1 + 2 * q 4 + 1 * q 6 + 2 * q 8) :=
  rowEq z [0,0,0,0,0,0,0,1,0,0] [10,2,0,0,2,0,1,0,2,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c3_12 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape false false true true) = f (2 * q 1) (12 * q 0 + 2 * q 1) :=
  rowEq z [0,2,0,0,0,0,0,0,0,0] [12,2,0,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c3_13 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape true false true true) = f (1 * q 3) (10 * q 0 + 2 * q 1 + 1 * q 2) :=
  rowEq z [0,0,0,1,0,0,0,0,0,0] [10,2,1,0,0,0,0,0,0,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c3_14 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape false true true true) = f (1 * q 5 + 1 * q 9) (6 * q 0 + 2 * q 1 + 3 * q 4 + 3 * q 8) :=
  rowEq z [0,0,0,0,0,1,0,0,0,1] [6,2,0,0,3,0,0,0,3,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

theorem c3_15 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape true true true true) = f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 4 + 1 * q 6 + 2 * q 8) :=
  rowEq z [0,0,0,0,0,0,0,1,0,0] [6,2,0,0,2,0,1,0,2,0] (by decide +kernel) (by simp [evalHist]; omega) (by simp [evalHist]; omega)

def parity (s : Bool) : Int := if s then -1 else 1
def sign4 (s t l r : Bool) := parity s * parity t * parity l * parity r
def complete (q : Nat → Nat) (f : Nat → Nat → Int) :=
  ∑ u : Bool, ∑ v : Bool, ∑ s : Bool, ∑ t : Bool, ∑ l : Bool, ∑ r : Bool,
    sign4 s t l r * applyRow q f u v (shape s t l r)
set_option maxHeartbeats 2000000 in
theorem assess (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    complete q f = formula f q := by
  simp only [complete,Fintype.sum_bool,sign4,parity,Bool.false_eq_true,↓reduceIte,
    c0_0 q f z, c0_1 q f z, c0_2 q f z, c0_3 q f z, c0_4 q f z, c0_5 q f z, c0_6 q f z, c0_7 q f z, c0_8 q f z, c0_9 q f z, c0_10 q f z, c0_11 q f z, c0_12 q f z, c0_13 q f z, c0_14 q f z, c0_15 q f z, c1_0 q f z, c1_1 q f z, c1_2 q f z, c1_3 q f z, c1_4 q f z, c1_5 q f z, c1_6 q f z, c1_7 q f z, c1_8 q f z, c1_9 q f z, c1_10 q f z, c1_11 q f z, c1_12 q f z, c1_13 q f z, c1_14 q f z, c1_15 q f z, c2_0 q f z, c2_1 q f z, c2_2 q f z, c2_3 q f z, c2_4 q f z, c2_5 q f z, c2_6 q f z, c2_7 q f z, c2_8 q f z, c2_9 q f z, c2_10 q f z, c2_11 q f z, c2_12 q f z, c2_13 q f z, c2_14 q f z, c2_15 q f z, c3_0 q f z, c3_1 q f z, c3_2 q f z, c3_3 q f z, c3_4 q f z, c3_5 q f z, c3_6 q f z, c3_7 q f z, c3_8 q f z, c3_9 q f z, c3_10 q f z, c3_11 q f z, c3_12 q f z, c3_13 q f z, c3_14 q f z, c3_15 q f z]
  unfold formula
  ring
#print axioms assess
end Short2755.Primary.RootGame.Alias29.FastPairs
