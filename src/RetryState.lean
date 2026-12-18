import RetryRates
namespace Short2755.Primary.RootGame.RetryBudget
open Windows RateAudit FitsCert ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 4000
set_option exponentiation.threshold 5000
attribute [local irreducible] Offer.pick Offer.failed Scan.gate acceptSplit
attribute [local irreducible] Offer.attempt Offer.position Offer.decode

def hit (F : Frozen) (d : Digest) :=
  readAt (Scan.gate (fun l => F.carry (Offer.position l).lf3)) d (fun _ => (1:ℚ)) 0

theorem hitMass (F : Frozen) : umean Digest (hit F) = Alt131.acc := by
  let _ : Nonempty Fiber := ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩⟩⟩
  let _ : Nonempty Accepted := ⟨acceptSplit.symm (⟨0,by decide⟩,Classical.arbitrary Draw)⟩
  unfold hit
  rw [RootInput.single,Scan.fullRate,umean_const,mul_one,mul_zero,add_zero]
theorem ok {A : Type} (x : A) (f : A → Except ℕ A) :
    (Except.ok x >>= f) = f x := rfl
theorem err {A : Type} (k : ℕ) (f : A → Except ℕ A) :
    (Except.error k >>= f) = Except.error k := rfl
theorem bounded (F : Frozen) (p : Offer.Pos) (r : List Offer.Pair) (k : ℕ)
    (h : Offer.status (Offer.search F p r) = some k) : k ≤ 3 := by
  unfold Offer.search at h
  cases z : F.offer p r with
  | none => simp [z, Offer.atCode,Offer.status, err] at h; omega
  | some x =>
    cases e : F.upper p 0 x with
    | none => simp [z,Offer.atCode,e,Offer.status, ok, err] at h; omega
    | some y =>
      cases f : F.upper p 1 y with
      | none => simp [z,Offer.atCode,e,f,Offer.status, ok, err] at h; omega
      | some t =>
        cases g : F.upper p 2 t <;> simp [z,Offer.atCode,e,f,g,Offer.status, ok] at h
        omega

theorem advance (F : Frozen) (s : Offer.State) (d : Digest) :
    (Offer.failed F s d).rej ≤ s.rej + 1 := by
  unfold Offer.failed
  cases Offer.decode F d with
  | none => exact Nat.le_succ _
  | some a =>
    simp only [Offer.failedAt,Offer.eval_attempt]
    split
    · exact Nat.le_succ _
    · generalize eq : Offer.position (acceptSplit a).1 = p
      cases e : Offer.failure F p with
      | none => exact Nat.le_succ _
      | some k =>
        have v := bounded F p _ k e
        simp [Offer.mark,not_lt.mpr v]

theorem miss (F : Frozen) (s : Offer.State) (d : Digest) :
    (hit F d = 0 ∧ Offer.pick F s d = none ∧ Offer.failed F s d = s) ∨ hit F d = 1 := by
  rw [Offer.reduce]
  unfold hit readAt Scan.decideAt Offer.failed Offer.decode
  rw [show (Offer.plan F).carry s = (fun l => F.carry (Offer.position l).lf3) by rfl]
  by_cases h : ∃ a, Scan.gate (fun l => F.carry (Offer.position l).lf3) a = d
  · right; rw [dif_pos h]
  · left; rw [dif_neg h,dif_neg h,dif_neg h]; exact ⟨rfl,rfl,rfl⟩
#print axioms miss
#print axioms hitMass
#print axioms advance
end
end Short2755.Primary.RootGame.RetryBudget
