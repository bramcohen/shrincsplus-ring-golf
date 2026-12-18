import Uniform2754RimArithmeticScalePool
import Uniform2754RimArithmeticDef
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 1300000
namespace Pool

def branches (r : ℕ) : ℕ → Hist Branch
  | 0 => [(⟨false,0,0,0⟩,1),(⟨true,min 1 r,0,r-1⟩,-1)]
  | n+1 => bind (branches r n) fun p => bind (branches r n) fun q => emit (join p q)

theorem eval_branches (r n : ℕ) (g : Branch → ℤ) :
    eval (branches r n) g = tree r n g := by
  induction n generalizing g with
  | zero => simp [branches,eval,tree,sub_eq_add_neg]
  | succ n ih => simp only [branches,eval_bind,eval_emit,ih,tree]

abbrev Row := Pattern × Cut × ℕ

def step (H : ℕ) (x : Row) (turn : Bool) : Hist Row :=
  let u := x.2.1
  let v := if turn then u.swap else u
  bind (branches (H-2) 2) fun p =>
    let out : Cut := (v.1-1,p.left)
    emit (x.1 ++ [(p.used,v.2 == 0,v.1 == 0)],
      (if turn then out.swap else out), x.2.2 + (p.cost + max p.right (v.2-1)))

theorem eval_step (H : ℕ) (x : Row) (g : Row → ℤ) :
    eval (step H x false ++ step H x true) g =
    slot H x.2.1 (fun s v d => g (x.1 ++ [s],v,x.2.2+d)) := by
  simp only [eval_append,step,eval_bind,eval_emit,eval_branches,slot,directedSlot]

def code (x : Row) : ℕ :=
  let p := x.1.foldl (fun n s => 8*n + 4*s.1.toNat + 2*s.2.1.toNat + s.2.2.toNat) 0
  128*(64*p + 8*x.2.1.1 + x.2.1.2) + x.2.2

/-- Merge signed duplicates after every slot, preserving physical orientations. -/
def census : List ℕ → Hist Row → Hist Row
  | [],L => L
  | H::hs,L => census hs (compress code (bind L fun x => step H x false ++ step H x true))

theorem eval_census (hs : List ℕ) (L : Hist Row) (g : Pattern → Cut → ℕ → ℤ) :
    eval (census hs L) (fun x => g x.1 x.2.1 x.2.2) =
    eval L (fun x => runSlots hs x.2.1 (fun p v d => g (x.1 ++ p) v (x.2.2 + d))) := by
  induction hs generalizing L with
  | nil => simp [census,runSlots]
  | cons H hs ih =>
    rw [census,ih,eval_compress,eval_bind]
    simp only [eval_step,runSlots,List.append_assoc,List.cons_append,
      List.nil_append,Nat.add_assoc]

def rows (hs : List ℕ) (u : Cut) : Hist Row := census hs (emit ([],u,0))

theorem eval_rows (hs : List ℕ) (u : Cut) (g : Pattern → Cut → ℕ → ℤ) :
    eval (rows hs u) (fun x => g x.1 x.2.1 x.2.2) = runSlots hs u g := by
  rw [rows,eval_census,eval_emit]
  simp

theorem block_eq (hs : List ℕ) (A : ℕ) (T : Moments) (u : Cut) (c h : ℕ) :
    block hs A T u c h =
    eval (rows hs u) (fun x => contract A T x.1 x.2.1 x.2.2 c h) :=
  (eval_rows hs u (fun p v d => contract A T p v d c h)).symm

#print axioms block_eq
end Pool
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
