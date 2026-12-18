import Uniform2754OrdinaryHistoryProbePortfolio
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


variable (k : Fin 3) (j : ℕ) (r : Ticket) (G : Ticket → ℚ)

def funded {n : ℕ} (T : Finset Probe) (a : Bucket n) := ∀ q ∈ T,collect k j r a q
def probeInvoice {n : ℕ} (T : Finset Probe) (a : Bucket n) :=
  (∏ i,G (a i)) * Masks.ind (funded k j r T a)

variable {n : ℕ}

def prepend (a : Ticket) (x : Bucket n) : Bucket (n+1) := Fin.cons a x

theorem fundStep (T : Finset Probe) (a : Ticket) (x : Bucket n) :
    funded k j r T (prepend a x) ↔
    funded k j r (T.filter fun q => ¬probe k j r a q) x := by
  simp only [funded,collect,prepend,Fin.exists_fin_succ,Fin.cons_zero,Fin.cons_succ,mem_filter]
  constructor
  · exact fun h q e => (h q e.1).resolve_left e.2
  intro h q e
  exact or_iff_not_imp_left.mpr (fun m => h q ⟨e,m⟩)

theorem avgPrepend (F : Bucket (n+1) → ℚ) :
    avg F = avg (fun a => avg (fun x => F (prepend a x))) := by
  rw [avgCongr (Fin.consEquiv (fun _ : Fin (n+1) => Ticket)).symm,avgProd]
  rfl

theorem allSweeps (T : Finset Probe) (n : ℕ) :
    weightedSweep k j r G n T = avg (fun a : Bucket n => probeInvoice k j r G T a) := by
  induction n generalizing T with
  | zero =>
    have h (a : Bucket 0) : funded k j r T a ↔ T=∅ := by
      constructor
      · intro e
        apply eq_empty_of_forall_notMem
        intro q hq
        obtain ⟨i,_⟩ := e q hq
        exact Fin.elim0 i
      rintro rfl q h
      simp at h
    simp only [probeInvoice,h,Fin.prod_univ_zero,one_mul,weightedSweep,avgConst]
  | succ n ih =>
    rw [weightedSweep,avgPrepend]
    apply congrArg avg
    funext a
    rw [ih,←avgTimes]
    apply congrArg avg
    funext x
    rw [probeInvoice,probeInvoice,fundStep,Fin.prod_univ_succ]
    simp only [prepend,Fin.cons_zero,Fin.cons_succ,mul_assoc]

variable (q : Probe)
def hits (a : Bucket n) :=
  univ.filter fun i => probe k j r (a i) q
def countHits (a : Bucket n) := (hits k j r q a).card

theorem countSame (a : Bucket n) (e : Equiv.Perm (Fin n)) :
    countHits k j r q (a ∘ e) = countHits k j r q a := by
  apply card_bij (fun i _ => e i)
  · exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  · exact fun _ _ _ _ h => e.injective h
  intro i h
  refine ⟨e.symm i,mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply i⟩
  simpa only [Function.comp_apply,e.apply_symm_apply] using (mem_filter.mp h).2

theorem sameInvoice (T : Finset Probe) (a : Bucket n) (e : Equiv.Perm (Fin n)) :
    probeInvoice k j r G T (a ∘ e) = probeInvoice k j r G T a := by
  have h : funded k j r T (a ∘ e) ↔ funded k j r T a := by
    unfold funded collect
    constructor
    · intro h q t
      obtain ⟨i,v⟩ := h q t
      exact ⟨e i,v⟩
    intro h q t
    obtain ⟨i,v⟩ := h q t
    exact ⟨e.symm i,by simpa only [Function.comp_apply,e.apply_symm_apply] using v⟩
  rw [probeInvoice,probeInvoice,h]
  exact congrArg (fun z => z * _) (Equiv.prod_comp e (fun i => G (a i)))

#print axioms allSweeps
#print axioms countSame
#print axioms sameInvoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
