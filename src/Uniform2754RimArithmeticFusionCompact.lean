import Uniform2754RimArithmeticFusionSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
set_option maxHeartbeats 1200000

def tag (r : RankAtom) := (r.1, r.2.1, r.2.2.1, r.2.2.2.1)
def code (r : RankAtom) := ((r.1*65536 + r.2.1)*65536 + r.2.2.1)*65536 + r.2.2.2.1
def partition (bit : ℕ) (l : List RankAtom) :=
  List.rec (motive := fun _ => List RankAtom × List RankAtom) ([],[])
    (fun r _ t => if ((code r % 65521) >>> bit) % 2 = 0 then (r::t.1,t.2) else (t.1,r::t.2)) l

theorem partition_perm (bit : ℕ) (l : List RankAtom) :
    ((partition bit l).1 ++ (partition bit l).2).Perm l := by
  induction l with
  | nil => exact .nil
  | cons r t ih =>
    unfold partition at *
    dsimp only
    split
    · exact ih.cons _
    · exact (List.perm_middle.trans (ih.cons _))

def sort (l : List RankAtom) : ℕ → List RankAtom :=
  Nat.rec l (fun i t => (partition i t).1 ++ (partition i t).2)

theorem sort_perm (l : List RankAtom) (b : ℕ) : (sort l b).Perm l := by
  induction b with
  | zero => exact .refl _
  | succ b ih => exact (partition_perm b (sort l b)).trans ih

def insert (r : RankAtom) : List RankAtom → List RankAtom
  | [] => [r]
  | s :: t => if tag r = tag s then
      (r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2+s.2.2.2.2) :: t
    else r :: s :: t

theorem insert_eq (r : RankAtom) (l : List RankAtom) (c f B : ℕ) :
    readRanks (insert r l) c f B = readRanks (r :: l) c f B := by
  cases l with
  | nil => rfl
  | cons s t =>
    rw [insert]
    split
    · next h =>
      rcases r with ⟨a,b,x,y,w⟩
      rcases s with ⟨a',b',x',y',v⟩
      simp only [tag,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      simp only [readRanks,List.map_cons,List.sum_cons,add_mul,add_assoc]
    · rfl

theorem compress_eq (l : List RankAtom) (c f B : ℕ) :
    readRanks (l.foldr insert []) c f B = readRanks l c f B := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.foldr_cons,insert_eq]
    simp only [readRanks,List.map_cons,List.sum_cons] at *
    rw [ih]

def compact (p : Pattern) :=
  (sort (Reduced.quickRanks p) 16).foldr insert []

theorem compact_eq (p : Pattern) (c f B : ℕ) :
    readRanks (compact p) c f B = packedRanks p c f B := by
  rw [compact,compress_eq,Reduced.quickRanks_eq,← readRanks_eq]
  unfold readRanks
  exact ((sort_perm _ _).map _).sum_eq

def compressed (w : ℕ) (p : Pattern) (c f : ℕ) := Reduced.fold w c f (compact p)
theorem compressed_eq (w : ℕ) (p : Pattern) : compressed w p = rank w p := by
  funext c f
  rw [compressed,Reduced.fold_eq,compact_eq,rank_eq]

#print axioms compressed_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
