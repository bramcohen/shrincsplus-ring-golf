import Uniform2754ChainLateProofDegree
import Uniform2754HighSourceOrbitClasses
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open Cover Finset Contacts Batch Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

theorem capacity {n h t : ℕ} {xs : List (Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)}
    (e : Complete f p t h xs) (hh : h ≤ 11) : degree h xs.length ≤ n := by
  by_cases z : trim h xs.length
  · rw [degree,if_pos z]
    have u := atMostLoad e hh
    omega
  rw [degree,if_neg z]
  have u := (mem_powersetCard.mp (menuCode e hh (by unfold trim at z;omega)).2.1).2
  have a := card_le_univ (owners xs)
  rw [Fintype.card_fin,u] at a
  exact a

def sizes (n h : ℕ) (c : Fin 9) :=
  (Icc 3 (n+2)).filter (fun m => classOf m = c ∧ degree h m ≤ n)

theorem projectedClass (k : Fin 3) (n j h : ℕ) (hh : h ≤ 11) (c : Fin 9)
    (Q : Ticket → ℚ) (nonneg : ∀ x, 0≤Q x) (A : Ticket → Bucket n → Prop)
    (necessary : ∀ b x, completeClass j h hh c k n b x → A x b)
    (rate : Ticket → Fin n → ℚ)
    (each : ∀ x m, m ∈ sizes n h c → ∀ b xs, A x b → realization k x j h b xs → xs.length=m →
      probability (fun b => A x b ∧ shape k (Event.path k x) j (retain h m xs) b) ≤
        Q x * ∏ a ∈ owners (retain h m xs), rate x a)
    (pos : ∀ x a, 0≤rate x a) :
    occurrenceCost (completeClass j h hh c) k n ≤ Load.unitCap k *
      avg (fun x => ∑ m ∈ sizes n h c,
        (templates h m).card * (Q x * orderedCost univ (rate x) (degree h m))) := by
  apply casesCost k n _ (fun _ => sizes n h c) (fun x m => bySize k x j h m (A x))
  · intro x b e
    let xs := selected k n j h hh x b
    have a : realization k x j h b xs := by
      unfold xs selected
      rw [dif_pos e.1]
      exact (physicalShapes k n j h x b e.1 hh).choose_spec.1
    exact ⟨xs.length,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨(counted k n j h hh x b c e).1,atMostLoad a hh⟩,e.2,capacity a hh⟩,
      necessary b x e,xs,a,rfl⟩
  intro x m hm
  exact projection k x (Q x) (nonneg x) (A x) (rate x) hh (each x m hm) (pos x)
#print axioms projectedClass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
