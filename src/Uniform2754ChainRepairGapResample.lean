import Uniform2754ChainRepairGapPatch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut
variable {k : Fin 3} {n b j : ℕ}

theorem preserveBefore {y w : Path} (h : Prefix (j+1) w y) (e : b=j/4)
    (a : Fin n → Path) (r : Ranks (Fin n)) (p : before y a b 0 false r) :
    before w a b 0 false r := by
  refine ⟨by simp,fun t l u => ?_⟩
  have v := p.2 t l u
  simp only [covered,Direct,GoodSend,Sibling,supply,h.1 t (by omega),h.1 (t+1) (by omega),
    h.2 t (by omega),Nat.add_sub_cancel] at *
  exact v

def resample (k : Fin 3) (n j : ℕ) (P : Occurrence) (z : Core k) : Tail (Fin n) :=
  fun _ a r => avg fun y : Core k =>
    observedAt k n P (patchCore (j+1) z y) (fromPath k ∘ a) r

theorem resamplePos (P : Occurrence) (z : Core k) (e : Bool) (a : Fin n → Path)
    (r : Ranks (Fin n)) : 0 ≤ resample k n j P z e a r :=
  div_nonneg (sum_nonneg fun _ _ => nonnegAvg _) (by positivity)

theorem resamplePoint (e : b=j/4) (P : Occurrence)
    (hp : ∀ a x, P k n a x → deepAt j k n a x) :
    avg (fun z => avg (fun a => avg (observedAt k n P z a)))  ≤ 
      avg (fun z => avg (fun a : Fin n → Core k =>
        avg (localFee (routeOf k z) (routeOf k ∘ a) b 0 (resample k n j P z) false))) := by
  rw [patchAvg (j+1)]
  refine avgMono fun z => ?_
  rw [swapAvg (A:=Core k) (B:=Fin n → Core k)]
  refine avgMono fun a => ?_
  rw [swapAvg (A:=Core k) (B:=Ranks (Fin n))]
  refine avgMono fun r => ?_
  rw [localFee]
  split
  · have q : fromPath k ∘ (routeOf k ∘ a)=a := by funext m;simp [fromRoute]
    simp only [resample,q];exact le_rfl
  rename_i t
  have u (y : Core k) (v : Extras k n) : ¬Cut.event k n P (patchCore (j+1) z y) a r v :=
    fun l => t (preserveBefore (patchPrefix (j+1) z y) e _ _ (implied k n b j e P hp _ a r v l))
  simp [observedAt,Masks.ind,u,avg]
#print axioms resamplePoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
