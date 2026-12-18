import Uniform2754ChainLateProofExterior
import Uniform2754ChainLateProofProfiles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open Cover Finset Contacts Batch Paired Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

variable {k : Fin 3} {n j h : ℕ} {A : Ticket → Bucket n → Prop}

theorem meanSum {I : Type} (s : Finset I) (F : Ticket → I → ℚ) :
    avg (fun x => ∑ i ∈ s, F x i) = ∑ i ∈ s, avg (fun x => F x i) := by
  unfold avg
  rw [←sum_div,sum_comm]

def projectedBill (n j h : ℕ) (c : Fin 9) (M : ℕ → ℚ) :=
  (∑ m ∈ sizes n h c, (shapeCount h m:ℚ) * M (degree h m)) * leafFactor n (j+1)

theorem moment (hn : n ≤ 28) (hj : j < 46) (lo : 2 ≤ h) (hh : h ≤ 11) (c : Fin 9)
    (seen : ∀ b, Exposed k (j+1) (fun x => A x b))
    (needed : ∀ b x, completeClass j h hh c k n b x → A x b)
    (F : Ticket → ℕ → ℚ) (M : ℕ → ℚ)
    (pay : ∀ x m, m ∈ sizes n h c → probability (bySize k x j h m (A x)) ≤
      (templates h m).card * F x (degree h m))
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => F x d) ≤ M d)
    (nn : ∀ d ≤ n, 0 ≤ M d) :
    occurrenceCost (completeClass j h hh c) k n ≤ projectedBill n j h c M := by
  refine (afterLeaf hj hh c seen needed _ pay).trans ?_
  rw [projectedBill,←mul_assoc,meanSum,mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by unfold leafFactor; positivity)
  apply sum_le_sum
  intro m hm
  obtain ⟨u,_,v⟩ := mem_filter.mp hm
  have mh := (mem_Icc.mp u).2
  rw [avgTimes,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (upper _ v) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (shapeBound h m lo hh (by omega))) (nn _ v))

theorem mixture {I : Type} (s : Finset I) (x : Ticket) (m : ℕ) (hh : h ≤ 11)
    (Q : I → ℚ) (rate : I → Fin n → ℚ) (P : I → Bucket n → Prop)
    (nonneg : ∀ a ∈ s, 0 ≤ Q a) (pos : ∀ a ∈ s, ∀ u, 0 ≤ rate a u)
    (cover : ∀ b, A x b → ∃ a ∈ s, P a b)
    (each : ∀ a ∈ s, ∀ b xs, P a b → realization k x j h b xs → xs.length=m →
      probability (fun b => P a b ∧ shape k (Event.path k x) j (retain h m xs) b) ≤
        Q a * ∏ u ∈ owners (retain h m xs), rate a u) :
    probability (bySize k x j h m (A x)) ≤
      (templates h m).card * ∑ a ∈ s, Q a * orderedCost univ (rate a) (degree h m) := by
  rw [mul_sum]
  apply bucketUnion _ s (fun a => bySize k x j h m (P a))
  · rintro b ⟨hb,v⟩
    obtain ⟨a,ha,w⟩ := cover b hb
    exact ⟨a,ha,w,v⟩
  exact fun a ha => projection k x _ (nonneg a ha) _ _ hh (each a ha) (pos a ha)
#print axioms moment
#print axioms mixture
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
