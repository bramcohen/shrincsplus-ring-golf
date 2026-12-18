import Uniform2754ChainRepairGapFreeShape
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace FreeBook
variable {a t : ℕ}
variable (d : Case n k a t) (e : ↥(∅ : Finset Spot) ↪ Fin n) (U : Finset (Fin n)) (z : Population n)

theorem admitted (c : Chart n k a t 40) (m : c∈Chart.same (book d) e U)
    (ok : c.compatible d.f 0 z) : common d.H d.A z := by
  obtain ⟨x,b,_,_,_,H,A,_⟩ := listing d c (mem_filter.mp m).1
  change c.H z.1 ∧ history (held k d.f t 0 c.A c.D) z.2 at ok
  rw [H,A] at ok
  exact ⟨ok.1.1,fun i => (ok.2 i).1.1⟩

theorem ranked (h : loose 10 d.H) (g : ∀ i,loose 10 (d.A i))
    {C : ℕ → ℚ} (rate : landingCeiling (Coins.Forty.on40 n k) C) :
    Chart.enough (book d) ∅ d.f 0 (fun _ => probability d.H*probability (history d.A)) C := by
  intro u T
  rw [Chart.rateSum _ d.f 0 (common d.H d.A) (fun c m z => admitted d u T z c m),mul_assoc _ (C T.card)]
  refine refreshed h g _ (fun z _ => ?_)
  simp_rw [shaped]
  exact rate T _ (fun v _ => occurs d u T z v)

def continuation (n a t : ℕ) (C : ℕ → ℚ) :=
  totalCensus n t 40 a 1 integerScale ∅ C

theorem total (h : loose 10 d.H) (g : ∀ i,loose 10 (d.A i))
    {C : ℕ → ℚ} (rate : landingCeiling (Coins.Forty.on40 n k) C)
    (time : a ≤ 29) (lo : 29 ≤ n) (hi : n ≤ 73) :
    avg (fun x => probability (request d x)) ≤
      (probability d.H*probability (history d.A)) * continuation n a t C := by
  refine (Chart.total (f:=d.f) (g:=0) integerScale lo hi (.skip le_rfl) le_rfl
    (by omega : a ≤ 40) d.time (by decide) (book d) (request d) ?_).trans ?_
  · intro x b hx
    obtain ⟨c,hc,z⟩ := (BatchPlan.compact (request d) (stampAt d) (emit d)).choose_spec.1 x b hx
    exact ⟨c,hc,z.1⟩
  have c : (∑ _ : ↥(∅ : Finset Spot) ↪ Fin n,probability d.H*probability (history d.A)) =
      probability d.H*probability (history d.A) := by
    rw [sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_coe,card_empty,
      Nat.descFactorial_zero,one_smul]
  unfold continuation
  refine (Chart.complete _ integerScale (by intro;norm_num [integerScale,flat]) a
    zero_le_one (ranked d h g rate) ?_).trans (le_of_eq (by rw [c]))
  intro v hv
  obtain ⟨x,b,_,_,_,_,_,u,_⟩ := listing d v hv
  let empty : ↥(∅ : Finset Spot) ↪ Fin n := ⟨fun z => False.elim (notMem_empty _ z.2),
    fun z => False.elim (notMem_empty _ z.2)⟩
  refine ⟨empty,?_⟩
  rw [u]
  funext i
  rw [schedule,dif_neg (by rintro ⟨z,_⟩;exact notMem_empty _ z.2)]
#print axioms total
end FreeBook
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

