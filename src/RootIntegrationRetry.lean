import RootIntegrationDecode
namespace Short2755.Primary.Grid.Join.CoverageSplit.RootInput
open ShrincsGolfCandidate.CodeW Finset Placement.Decode
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 5000

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A]
def readAt (e : A ↪ B) (b : B) (g : A → ℚ) (fallback : ℚ) :=
  if h : ∃ a, e a = b then g h.choose else fallback

omit [Fintype B] [Nonempty A] in
theorem onImage (e : A ↪ B) (a : A) (g : A → ℚ) (c : ℚ) :
    readAt e (e a) g c = g a := by
  unfold readAt
  rw [dif_pos (show ∃ x, e x = e a from ⟨a,rfl⟩)]
  exact congrArg g (e.injective (Exists.choose_spec (show ∃ x, e x = e a from ⟨a,rfl⟩)))

def rate (e : A ↪ B) := ((univ.map e).card : ℚ) / Fintype.card B
theorem single (e : A ↪ B) (g : A → ℚ) (c : ℚ) [Nonempty B] :
    umean B (fun b => readAt e b g c) = rate e * umean A g + (1-rate e)*c := by
  have eq : ∑ b, (readAt e b g c - c) = ∑ a, (g a - c) := by
    rw [← sum_subset (subset_univ (univ.map e)) (f := fun b => readAt e b g c - c)
      (by
        intro b _ h
        have hn : ¬ ∃ a, e a = b := by simpa [mem_map] using h
        simp [readAt,hn])]
    simp only [sum_map,onImage]
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at eq
  unfold rate umean
  rw [card_map,card_univ]
  have ha : (Fintype.card A : ℚ) ≠ 0 := by positivity
  have hb : (Fintype.card B : ℚ) ≠ 0 := by positivity
  field_simp
  linarith only [eq]

def firstHit (e : A ↪ B) (g : A → ℚ) : (n : ℕ) → (Fin n → B) → ℚ
  | 0, _ => 0
  | n+1, t => readAt e (t 0) g (firstHit e g n (fun i => t i.succ))

theorem geometric (e : A ↪ B) (g : A → ℚ) (n : ℕ) [Nonempty B] :
    umean (Fin n → B) (firstHit e g n) =
      (1-(1-rate e)^n) * umean A g := by
  induction n with
  | zero => simp [firstHit,umean]
  | succ n ih =>
    let E := (Fin.consEquiv (fun _ : Fin (n+1) => B))
    rw [← average E,umean_prod]
    simp only [firstHit,E,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ]
    have p (b : B) : umean (Fin n → B) (fun t => readAt e b g (firstHit e g n t)) =
        readAt e b g (umean (Fin n → B) (firstHit e g n)) := by
      unfold readAt
      split <;> simp [*,umean_const]
    simp_rw [p]
    rw [single,ih,pow_succ]
    ring

theorem retry (z : Residue) (U n : ℕ) (f : Location → Choice → ℚ) :
    umean (Fin n → Digest) (firstHit (fixed z)
      (fun a => f (acceptSplit a).1 (unpack U (acceptSplit a).2)) n) =
      (1-(1-Alt131.acc)^n) * umean Location (fun l => umean Choice (f l)) := by
  let _ : Nonempty Fiber := ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩⟩⟩
  let _ : Nonempty Accepted := ⟨acceptSplit.symm (⟨0, by decide⟩,Classical.arbitrary Draw)⟩
  have r : rate (fixed z) = Alt131.acc := by
    unfold rate
    rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    exact probability z
  rw [geometric,r,average acceptSplit (fun p => f p.1 (unpack U p.2)),umean_prod]
  simp only [sample]
#print axioms retry
end
end Short2755.Primary.Grid.Join.CoverageSplit.RootInput
