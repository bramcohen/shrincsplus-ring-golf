import Uniform2754ChainRadiusProofTiny
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}
open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r
namespace LatePair
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
section
section
abbrev J (i : Fin 4) := ceilingDepth i
abbrev C (i : Fin 4) := History2754.catalogue i (J i)
def levelsAt (i : Fin 4) : Finset ℕ :=
  if i.val < 2 then {0,2,6,14,30,62,126,254,510} else {0,4,12,28,60,124,252,508}

theorem menuHeights (i : Fin 4) : heights (J i) (C i) = levelsAt i := by
  fin_cases i <;> decide +kernel

theorem extra (j : ℕ) : (Pilot.actual j).ctx.extra = 0 := by rfl

#print axioms menuHeights

end

def below (L : Finset ℕ) (h : ℕ) := (L.filter (· < h)).sup id

def empty (L : Finset ℕ) (f : ℕ → ℕ → Move) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => false
  | n+1,h,k,b =>
    if k=0 then false else
    match f h k with
    | .stop => false
    | .draw => if b=0 then true else
        (List.range (h+1)).all fun v => if v ∈ L ∧ 0 < v then empty L f n h (k-v) (b-1) else true
    | .split c =>
      if k ≤ c*h then
        (List.range (min b c+1)).all fun m => decide (m*h < k) && empty L f n (below L h) (k-m*h) (b-m)
      else false

theorem skip {j : ℕ} {C : Finset Wide.Ticket} {f : ℕ → ℕ → Move} {n h k b : ℕ} {g : Cards → ℚ}
    (test : empty (heights j C) f n h k b = true) (limit : ∀ a, b < a.length → g a = 0) :
    stList j C f n h k g = 0 := by
  induction n generalizing h k b g with
  | zero => simp [empty] at test
  | succ n ih =>
    rw [empty] at test
    rw [stList]
    split
    · rename_i e; simp [e] at test
    rename_i ne
    rw [if_neg ne] at test
    cases e : f h k <;> simp only [e] at test
    · contradiction
    · apply sum_eq_zero
      intro v hv
      by_cases bz : b=0
      · have zero : (fun d => g (supportedAt j C v ::d)) = fun _ => 0 := by
          funext d; apply limit; simp [bz]
        rw [zero]
        rw [Sparse.stZero,mul_zero]
      rw [if_neg bz] at test
      obtain ⟨pos,le⟩ := (mem_filter.mp hv).2
      have ok := List.all_eq_true.mp test v (List.mem_range.mpr (by omega))
      rw [if_pos ⟨(mem_filter.mp hv).1,pos⟩] at ok
      rw [ih ok (fun a ha => limit (supportedAt j C v ::a) (by simp;omega)),mul_zero]
    · rename_i c
      by_cases hk : k ≤ c*h
      · simp only [if_pos hk] at test ⊢
        apply sum_eq_zero
        intro m hm
        by_cases bm : b < m
        · have zero : (fun d => g (List.replicate m (supportedAt j C h) ++ d)) = fun _ => 0 := by
            funext d; apply limit; simp;omega
          split
          · rw [limit _ (by simp;omega),zero_div]
          rw [zero]
          rw [Sparse.stZero,zero_div]
        have ok := List.all_eq_true.mp test m (List.mem_range.mpr (by have := mem_range.mp hm;omega))
        simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
        rw [if_neg (not_le.mpr ok.1),ih (h:=belowHeight j C h) ok.2 (fun a ha =>
            limit (List.replicate m (supportedAt j C h) ++ a) (by simp;omega)),zero_div]
      simp [hk] at test

#print axioms skip
end

section
section
def top (i : Fin 4) := if i.val < 2 then 510 else 508
def mid (i : Fin 4) := if i.val < 2 then 254 else 252
def low (i : Fin 4) := if i.val < 2 then 126 else 124
def due (q : ℕ) (i : Fin 4) (z : ℕ) := floorDue q (Ordinary2754.cap q) i z
def f (q : ℕ) (i : Fin 4) := rule q (8+i.val)

def Check (q : ℕ) (i : Fin 4) (k : ℕ) :=
  mid i < k ∧ k ≤ 2*mid i ∧ k ≤ top i ∧
  opcode q (8+i.val) (top i) k = 2 ∧ opcode q (8+i.val) (mid i) k = 2 ∧
  empty (levelsAt i) (f q i) 519 (low i) k 2 = true ∧
  empty (levelsAt i) (f q i) 519 (low i) (k-mid i) 1 = true

theorem cut3 (i : Fin 4) (z : ℕ) (hz : z=1 ∨ z=3) : Check 3 i (due 3 i z) := by
  rcases hz with rfl|rfl <;> fin_cases i <;> unfold Check <;> decide +kernel

theorem steps (i : Fin 4) :
    Draws.ceiling (J i) (C i) = top i ∧
    belowHeight (J i) (C i) (top i) = mid i ∧
    belowHeight (J i) (C i) (mid i) = low i := by
  unfold Draws.ceiling belowHeight
  rw [menuHeights]
  fin_cases i <;> decide +kernel

#print axioms cut3

end

def card (i : Fin 4) (h : ℕ) := supportedAt (J i) (C i) h
def A (i : Fin 4) := card i (top i)
def B (i : Fin 4) := card i (mid i)

theorem roll {q : ℕ} {i : Fin 4} {k : ℕ} (hc : Check q i k) (G : Cards → ℚ)
    (lim : ∀ a : Cards, 2 < a.length → G a = 0) :
    stList (J i) (C i) (f q i) 521 (Draws.ceiling (J i) (C i)) k G =
    G [A i] + G [B i,B i] / 2 := by
  obtain ⟨m,h,h',op,om,t,s⟩ := hc
  obtain ⟨hh,hm,hl⟩ := steps i
  have mt : 0 < mid i := by unfold mid; split <;> decide
  have kt : 0 < k := by omega
  have nk : ¬ k = 0 := by omega
  have nt : ¬ top i = 0 := by omega
  have fst : f q i (top i) k = .split 1 := by
    have a : (k+top i-1)/top i=1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    simp [f,rule,op,nt,a]
  have snd : f q i (mid i) k = .split 2 := by
    have a : (k+mid i-1)/mid i=2 := by
      apply Nat.div_eq_of_lt_le <;> omega
    simp [f,rule,om,mt.ne',a]
  rw [←menuHeights] at t s
  have x := skip t (g:=G) lim
  have y := skip s (g:=fun l => G (supportedAt (J i) (C i) (mid i) :: l))
    (fun l e => lim _ (by simp;omega))
  rw [hh,stList,if_neg nk,fst]
  simp only [one_mul,h',if_true,sum_range_succ,sum_range_zero,zero_add,
    zero_mul,Nat.sub_zero,List.replicate_zero,List.nil_append,hm,
    Nat.not_le.mpr kt,List.replicate_one]
  rw [stList,if_neg nk,snd]
  simp only [h,if_true,sum_range_succ,sum_range_zero,zero_add,zero_mul,Nat.sub_zero,
    one_mul,List.replicate_zero,List.nil_append,hl,Nat.not_le.mpr kt,Nat.not_le.mpr m,
    List.replicate_one,List.singleton_append,x,y]
  norm_num [A,B,card,Nat.factorial,List.replicate_succ]
  <;> ring

#print axioms roll

end

def trace : List (Fin 4) → (Cards → ℚ) → ℚ
  | [],G => G []
  | i::ds,G => trace ds (fun b => G (A i::b)) + trace ds (fun b => G (B i::B i::b)) / 2

def runLate (q : ℕ) :=
  stackList ceilingDepth (fun i => due q i q) (f q) 521

theorem expand (q : ℕ) (ok : ∀ i, Check q i (due q i q)) (ds : List (Fin 4)) (G : Cards → ℚ)
    (lim : ∀ a : Cards, 2 < a.length → G a=0) :
    runLate q ds G = trace ds G := by
  unfold runLate
  induction ds generalizing G with
  | nil => rfl
  | cons i ds ih =>
    rw [stackList,trace]
    have z (a : Cards) (ha : 2 < a.length) : (fun b => G (a++b)) = fun _ => 0 := by
      funext b
      exact lim _ (by simp;omega)
    rw [roll (ok i) _ (fun a ha => by rw [z a ha,Sparse.stackZero])]
    simp only [List.cons_append,List.nil_append]
    rw [ih _ (fun a ha => lim _ (by simp;omega)),ih _ (fun a ha => lim _ (by simp;omega))]

#print axioms expand

end

def slots (p : Fin 4 → Prop) := ([0,1,2,3] : List (Fin 4)).filter fun i => decide (p i)

theorem memFirst (p : Fin 4 → Prop) (ds : List (Fin 4)) {i : Fin 4}
    (h : History2754.firstLoss p ds = some i) : p i := by
  induction ds with
  | nil => contradiction
  | cons d ds ih =>
    rw [History2754.firstLoss] at h
    split at h
    · cases h;assumption
    exact ih h

theorem squash (p : Fin 4 → Prop) (G : Cards → ℚ) (lim : ∀ a : Cards, 2 < a.length → G a=0) :
    PackedRow.fine 3 (Ordinary2754.cap 3) 3 1 p (f 3) 521 G = trace (slots p) G := by
  have t := expand 3 (fun i => cut3 i 3 (Or.inr rfl)) (slots p) G lim
  unfold PackedRow.fine
  cases e : History2754.firstLoss p [0,1,2,3] with
  | none => exact t
  | some i =>
    dsimp only
    by_cases a : 2 ≤ i.val ∧ (∀ j,p j → j=i)
    · rw [if_pos a]
      have eq : slots p = [i] := by
        have h (j : Fin 4) : p j ↔ j=i := ⟨a.2 j,fun z => z.symm ▸ memFirst p _ e⟩
        unfold slots
        fin_cases i <;> simp [h]
      rw [eq]
      exact roll (cut3 i 1 (Or.inl rfl)) G lim
    rw [if_neg a]
    exact t

#print axioms squash

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
