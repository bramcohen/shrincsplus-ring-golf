import Uniform2754RimArithmeticScaleAdaptiveRoute
import Uniform2754RimArithmeticStream
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
open Pool
set_option maxHeartbeats 1600000
abbrev Line := Pattern × Pair
abbrev Claim := Pattern × List Pair × Endpoints

def line (j : Job) : Line := (j.p,j.before,j.after)

def score (g : Pattern → Cut → ℕ → ℤ) (x : Line) :=
  eval x.2.1 fun d => eval x.2.2 fun z => g x.1 z.1 (d+z.2)

private theorem flat {α β : Type} (L : List α) (f : α → List β) (g : β → ℤ) :
    ((L.flatMap f).map g).sum = (L.map fun x => ((f x).map g).sum).sum := by
  induction L <;> simp_all

theorem score_sum {H : ℕ} (B : Bank H) (K : Bank (H-2)) (u : Cut)
    (g : Pattern → Cut → ℕ → ℤ) :
    (((jobs B K u).map line).map (score g)).sum =
      runSlots [H,H-1,H-2,H-2-1] u g := by
  rw [show [H,H-1,H-2,H-2-1] = [H,H-1]++[H-2,H-2-1] by rfl,
    run_halves [H,H-1] [H-2,H-2-1],←B.property,←K.property]
  let f := fun p v d => eval (K.val v) (fun y => g (p++y.1) y.2.1 (d+y.2.2))
  have a (p : Pattern) (v : Cut) (d : ℕ) := grouped_sum (α:=Pattern) (β:=Cut × ℕ) (K.val v)
    (fun q t => g (p++q) t.1 (d+t.2))
  have b (p : Pattern) (L : Hist (Cut × ℕ)) := grouped_sum (α:=Cut) (β:=ℕ) L (f p)
  have t := grouped_sum (α:=Pattern) (β:=Cut × ℕ) (B.val u)
    (fun p v => f p v.1 v.2)
  unfold f at b t
  have h (p : Pattern) (v : Cut) (D : Hist ℕ) :
      ((grouped (K.val v)).map fun z =>
        eval D fun d => eval z.2 fun y => g (p++z.1) y.1 (d+y.2)).sum =
      eval D (fun d => eval (K.val v) (fun y => g (p++y.1) y.2.1 (d+y.2.2))) := by
    simp only [←a,eval_map_sum]
  simp only [jobs,List.map_map,Function.comp_def,flat,score,line,h,b,t,halves]

def partition (bit : ℕ) (L : List Line) :=
  List.rec (motive := fun _ => List Line × List Line) ([],[])
    (fun r _ t => if ((Pool.code (r.1,(0,0),0)) >>> (bit+13)) % 2 = 0 then
      (r::t.1,t.2) else (t.1,r::t.2)) L

theorem partition_perm (bit : ℕ) (L : List Line) :
    ((partition bit L).1 ++ (partition bit L).2).Perm L := by
  induction L with
  | nil => exact .nil
  | cons r t ih =>
    unfold partition at *
    dsimp only
    split
    · exact ih.cons _
    · exact List.perm_middle.trans (ih.cons _)

def sort (L : List Line) : ℕ → List Line :=
  Nat.rec L (fun i t => (partition i t).1 ++ (partition i t).2)

theorem sort_perm (L : List Line) (b : ℕ) : (sort L b).Perm L := by
  induction b with
  | zero => exact .refl _
  | succ b ih => exact (partition_perm b (sort L b)).trans ih

def sorted (L : List Job) := sort (L.map line) 12

def lines (C : List Claim) : List Line :=
  C.flatMap fun a => a.2.1.map (fun p => (a.1,p))
def payload (C : List Claim) : Support := C.map (fun a => (a.1,a.2.2))
def ready (C : List Claim) := C.all (fun a => verifyRoute a.2.1 a.2.2)

theorem covered {H : ℕ} (B : Bank H) (K : Bank (H-2)) (u : Cut)
    (C : List Claim) (ok : ready C = true) (matchJobs : sorted (jobs B K u) = lines C) :
    Covers [H,H-1,H-2,H-2-1] u (payload C) := by
  intro g
  let f := fun p v d => g p (ascending v) d
  have e : (sorted (jobs B K u)).Perm ((jobs B K u).map line) := sort_perm _ _
  have y := (e.map (score f)).sum_eq
  rw [matchJobs,score_sum] at y
  refine Eq.trans ?_ y
  simp only [lines,payload,flat,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  exact (route_sound _ _ (List.all_eq_true.mp ok a ha) (g a.1)).symm

abbrev Certified := {r : Claim // verifyRoute r.2.1 r.2.2 = true}

theorem ready_cert (L : List Certified) : ready (L.map Subtype.val) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
  exact r.property

#print axioms covered
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive
