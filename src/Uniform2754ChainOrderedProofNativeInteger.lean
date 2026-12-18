import Uniform2754ChainOrderedProofNativeGroup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census

structure Tick where
  idle : ℕ
  fresh : ℕ
  joins : ℕ
  select : ℕ

def tick (u : ℕ) (a : Rates) : Tick :=
  ⟨⌈u*a.away⌉₊,⌈u*(a.away*a.fresh)⌉₊,⌈u*a.joins⌉₊,⌈u*a.selected⌉₊⟩

def tickStep (t : Tick) (M : ℕ → ℕ → ℕ → ℕ) (d c r : ℕ) :=
  t.idle*M d c r + t.fresh*M d c (r+1) + t.joins*M d (c+1) r +
  if d=0 then 0 else t.select*M (d-1) c r

def tickRun (T : ℕ → ℕ → ℕ) (L : List Tick) :=
  L.foldr tickStep (fun d c r => if d=0 then T c r else 0)

private theorem unitMul (z : ℚ) (x : ℚ) (u v N : ℕ)
    (x0 : 0 ≤ x) (h : (v : ℚ)*x ≤ N) :
    (u:ℚ)*v*(z*x) ≤ ((⌈u*z⌉₊*N : ℕ) : ℚ) := by
  rw [show (u:ℚ)*v*(z*x)=u*z*(v*x) by ring,Nat.cast_mul]
  exact mul_le_mul (Nat.le_ceil _) h (by positivity) (by positivity)

theorem tickBound (a : Rates) (u v : ℕ) (M : Matrix3) (N : ℕ → ℕ → ℕ → ℕ) (q : NN M)
    (h : ∀ d c r, (v:ℚ)*M d c r ≤ N d c r) (d c r : ℕ) :
    (u:ℚ)*v*addEntry a M d c r ≤ (tickStep (tick u a) N d c r : ℚ) := by
  have X : (u:ℚ)*v*(if d=0 then 0 else a.selected*M (d-1) c r) ≤
      ↑(if d=0 then 0 else (tick u a).select*N (d-1) c r : ℕ) := by
    split
    · simp
    exact unitMul _ _ _ _ _ (q ..) (h ..)
  unfold addEntry tickStep
  rw [mul_add a.away, ← mul_assoc a.away, mul_add]
  simp only [mul_add,Nat.cast_add]
  exact add_le_add (add_le_add (add_le_add
    (unitMul _ _ _ _ _ (q ..) (h ..))
    (unitMul _ _ _ _ _ (q ..) (h ..))) (unitMul _ _ _ _ _ (q ..) (h ..))) X

theorem tickPrice (F : ℕ → ℕ → ℚ) (ff : ∀ i j,0 ≤ F i j) (u v : ℕ)
    (T : ℕ → ℕ → ℕ) (ft : ∀ c r, (v:ℚ)*F c r ≤ T c r)
    (L : List Rates) (pos : ∀ x ∈ L, Nonnegative x) (d c r : ℕ) :
    (↑(v*u^L.length):ℚ)*evaluate (L : Multiset Rates) F d c r ≤
      (tickRun T (L.map (tick u)) d c r : ℚ) := by
  induction L generalizing d c r with
  | nil =>
    by_cases h : d=0 <;> simp [evaluate,tickRun,h,ft]
  | cons a L ih =>
    have h : ∀ x ∈ L, Nonnegative x := fun x hx => pos x (List.mem_cons_of_mem _ hx)
    have q := evalNN F ff (B:=(L : Multiset Rates)) (by simpa using h)
    have t := tickBound a u (v*u^L.length) _ _ q (ih h) d c r
    rw [List.length_cons,pow_succ,←mul_assoc,mul_comm _ u,Nat.cast_mul]
    simpa only [evaluate,show ((a :: L : List Rates) : Multiset Rates) = a ::ₘ (L : Multiset Rates) by rfl,Multiset.foldr_cons,List.map_cons,tickRun,
      List.foldr_cons] using t

def chargeNat (u v : ℕ) (k : Fin 3) (p : Fin 44) (s m : ℕ) (tag : Paired.Status → Group)
    (L : List Group) :=
  tickRun (fun c r => ⌈(v:ℚ)*coefficient p m c r⌉₊)
    (L.map (tick u ∘ ceilingRates k p.val s m tag)) m 0 0

theorem chargeLe (u v : ℕ) (k : Fin 3) (p : Fin 44) (s m : ℕ) (tag : Paired.Status → Group)
    (L : List Group) :
    (↑(v*u^L.length):ℚ)*amount k p s m tag L ≤ (chargeNat u v k p s m tag L : ℚ) := by
  have h := tickPrice (coefficient p m) (coefficientNN p m) u v _
    (fun _ _ => Nat.le_ceil _) (L.map (ceilingRates k p.val s m tag)) (by
      intro a h
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
      exact ratePos ..) m 0 0
  simpa only [chargeNat,amount,line,List.map_map,List.length_map,Multiset.map_coe] using h
#print axioms chargeLe
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
