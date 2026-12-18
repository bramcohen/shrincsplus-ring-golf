import Uniform2754ChainRepairGapShortDigit
import Uniform2754ChainRepairGapFail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {k : Fin 3} {n c : ℕ} {z : Core k} {x : Fin n → Core k}
    {g : Fin n → Status} {b : Fin 11} {e : Bool} {P : Occurrence}
    {y : Row (Fin n) b} {r : Ranks (Fin n)}

def fits (c : ℕ) (d : Mask) := ∀ i∈d,i.val<c

theorem roleTime {d : Mask} (l : Labeling (needMask e d) (Fin n))
    (h : fits c d) (a : Fin n) (i : Fin 4) (o : Bool)
    (m : role l a=some (i,o)) : i.val ≤ c := by
  unfold role at m
  split at m
  · rename_i u
    have v := (mem_filter.mp u.choose.1.property).2
    have t := congrArg Fin.val (congrArg Prod.fst (Option.some.inj m))
    change u.choose.1.val.val=i.val at t
    split at v
    · omega
    have w := h _ v
    simp only at w
    omega
  contradiction

abbrev ShortList (z : Core k) (b : Fin 11) (g : Fin n → Status) (e : Bool)
    (d : Mask) (l : Labeling (needMask e d) (Fin n)) :=
  Choices g (Event.width k) b.val (flipWord (routeOf k z) (4*b.val)) (role l)

theorem partialSelect (hc : c<4) (hp : ∀ a x,P k n a x → deepAt (4*b.val+c) k n a x)
    {A S : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    (u : ∀ a,Package (routeOf k) Prod.fst (routeOf k z) (S a) (A a) b.val (M a) (g a))
    (mem : ∀ a,x a ∈ S a) (prior : priorDuty z b.val e x)
    (v : fixedCell (4*b.val+c) (b.val+1) z (put b y r) P x ≠ 0) :
    ∃ d : Mask, fits c d ∧ ∃ l : Labeling (needMask e d) (Fin n),
      ∃ i : ShortList z b g e d l, ShortMask b c d (picked i) y ∧
        ∀ a,Short b.val c z (x a) (picked i a) := by
  obtain ⟨s,h⟩ := fixedStops hp v
  let C := fun j => covered (routeOf k z) (routeOf k ∘ x) (clamp (b.val+1) (put b y r) s) (4*b.val+j)
  let d := univ.filter (fun j : Fin 4 => j.val<c ∧ ¬C j.val)
  have fd : fits c d := fun _ m => (mem_filter.mp m).2.1
  have duty : Duties (routeOf k z) (4*b.val) (needMask e d) (routeOf k ∘ x) := by
    intro j hj
    have m := (mem_filter.mp hj).2
    split at m
    · rename_i eq;rw [eq,Nat.add_zero];exact prior m
    have ⟨l,f⟩ := (mem_filter.mp m).2
    simp only at l
    have t := (h.2 (4*b.val+(j.val-1)) (by omega)).resolve_left f
    rw [show 4*b.val+(j.val-1)+1=4*b.val+j.val by omega] at t
    exact ⟨by omega,t⟩
  obtain ⟨l,a⟩ := distribute duty
  have choice (j : Fin n) : ∃ i : Fin (offers (g j) (Event.width k) b.val
      (flipWord (routeOf k z) (4*b.val)) (role l j)).length,
      Short b.val c z (x j) ((offers (g j) (Event.width k) b.val
      (flipWord (routeOf k z) (4*b.val)) (role l j)).get i) := by
    obtain ⟨q,m,u⟩ := shortMenu (u j) b.isLt hc (mem j) (roleTime l fd j) (a j)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
    exact ⟨i,u⟩
  choose i m using choice
  refine ⟨d,fd,l,i,?_,m⟩
  intro t lt
  rw [←shortDigit b hc (q:=picked i) m y r s t lt]
  change C t.val ↔ _
  by_cases eq : t.val=c
  · have no : ¬C c := h.1
    simp [eq,no]
  simp [d,show t.val<c by omega]
#print axioms partialSelect
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
