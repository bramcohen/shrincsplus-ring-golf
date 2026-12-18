import Alias29ExactDraw
namespace Short2755.Primary.RootGame.Alias29.Batch
open Distinct ShrincsGolfCandidate.CodeW RateAudit Finset _root_.Alias29.Digest
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
abbrev Bucket (n : ℕ) := Fin n → Ticket
def extend (n : ℕ) : Bucket n × Ticket ≃ Bucket (n+1) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (n+1) => Ticket))
def append (n : ℕ) := extend n
theorem appended (n : ℕ) (f : Bucket (n+1) → ℚ) :
    umean (Bucket n × Ticket) (fun u => f (append n u)) = umean (Bucket (n+1)) f :=
  umean_equiv (extend n) f
variable {J : Type} [Fintype J] [DecidableEq J]
abbrev Body (c : J → ℕ) := (i : J) → Bucket (c i)
abbrev Rest (c : J → ℕ) (j : J) := (i : {i // i ≠ j}) → Bucket (c i)
def before (c : J → ℕ) (j : J) :
    Body c × Ticket ≃ Rest c j × (Bucket (c j) × Ticket) :=
  let split := (Equiv.piSplitAt j (fun i => Bucket (c i))).trans (Equiv.prodComm _ _)
  (Equiv.prodCongr split (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

def after (c : J → ℕ) (j : J) :
    Body (tick c j) ≃ Rest c j × Bucket (c j+1) :=
  let split := (Equiv.piSplitAt j (fun i => Bucket (tick c j i))).trans (Equiv.prodComm _ _)
  split.trans (Equiv.prodCongr (Equiv.piCongrRight (fun i : {i // i ≠ j} =>
    Equiv.cast (congrArg Bucket (show tick c j i = c i by simp [tick,Ne.symm i.property]))))
    (Equiv.cast (congrArg Bucket (show tick c j j = c j + 1 by simp [tick]))))

def insertAt (c : J → ℕ) (j : J) (H : Body c) (x : Ticket) : Body (tick c j) :=
  let t := before c j (H,x)
  (after c j).symm (t.1,append (c j) t.2)

theorem inserted (c : J → ℕ) (j : J) (f : Body (tick c j) → ℚ) :
    umean (Body c) (fun H => umean Ticket (fun x => f (insertAt c j H x))) =
      umean (Body (tick c j)) f := by
  let g := fun z : Rest c j × (Bucket (c j) × Ticket) =>
    f ((after c j).symm (z.1,append (c j) z.2))
  rw [←umean_prod (fun z : Body c × Ticket => f (insertAt c j z.1 z.2))]
  refine (umean_equiv (before c j) g).trans ?_
  rw [←umean_equiv (after c j).symm f,umean_prod,umean_prod]
  exact umean_congr fun R => appended (c j) (fun y => f ((after c j).symm (R,y)))

-- Each step performs one fresh request. Only a successful request continues.
def batch (step : (J → Ticket → ℚ) → ℚ) (g : (c : J → ℕ) → Body c → ℚ) :
    ℕ → (c : J → ℕ) → Body c → ℚ
  | 0,c,H => g c H
  | n+1,c,H => step (fun j x => batch step g n (tick c j) (insertAt c j H x))

omit [DecidableEq J] in
theorem commute {A : Type} [Fintype A] (ρ : Law J) (f : J → A → ℚ) :
    umean A (fun a => ρ.ev (fun j => f j a)) = ρ.ev (fun j => umean A (f j)) := by
  unfold Law.ev
  rw [umean_sum univ (fun j a => ρ.wt j * f j a)]
  simp_rw [umean_mul_left]

theorem batchMean (step : (J → Ticket → ℚ) → ℚ) (ρ : Law J) (u : ℚ)
    (h : ∀ f, step f = u * ρ.ev (fun j => umean Ticket (f j)))
    (g : (c : J → ℕ) → Body c → ℚ) (n : ℕ) (c : J → ℕ) :
    umean (Body c) (batch step g n c) =
    u^n * roll ρ (fun t => umean (Body t) (fun H => g t H)) n c := by
  induction n generalizing c with
  | zero => simp only [pow_zero, one_mul, roll, batch]
  | succ n ih =>
    rw [roll,pow_succ' u n,mul_assoc u]
    have b : batch step g (n+1) c = fun H => u * ρ.ev (fun j =>
        umean Ticket (fun x => batch step g n (tick c j) (insertAt c j H x))) := by
      funext H
      rw [batch,h]
    rw [b,umean_mul_left,commute ρ (fun j H =>
      umean Ticket (fun x => batch step g n (tick c j) (insertAt c j H x)))]
    simp_rw [inserted,ih]
    rw [RootGame.mul]

theorem batchStart (step : (J → Ticket → ℚ) → ℚ) (ρ : Law J) (u : ℚ)
    (h : ∀ f, step f = u * ρ.ev (fun j => umean Ticket (f j)))
    (g : (c : J → ℕ) → Body c → ℚ) (n : ℕ) :
    batch step g n (fun _ => 0) default =
    u^n * roll ρ (fun t => umean (Body t) (fun H => g t H)) n (fun _ => 0) := by
  have b := batchMean step ρ u h g n (fun _ => 0)
  let f := batch step g n (fun _ => 0)
  have eq : f = fun _ => f default := by
    funext H
    apply congrArg f
    funext j i
    exact Fin.elim0 i
  change umean _ f = _ at b
  rw [eq,umean_const] at b
  exact b

theorem rawDraws (m : Census.Mask (Fin 512)) (t : Carry) (g : (c : Place → ℕ) → Body c → ℚ) (n : ℕ) :
    batch (fun f => umean Answer (oneDraw m t f)) g n (fun _ => 0) default =
    (odds m)^n * roll m.law (fun u => umean (Body u) (g u)) n (fun _ => 0) :=
  batchStart _ _ _ (exactDraw m t) g n
#print axioms rawDraws
end
end Short2755.Primary.RootGame.Alias29.Batch
