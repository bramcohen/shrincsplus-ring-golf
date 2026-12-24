import Uniform2754ChainLateProofSatDecide

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024

/-- Zero denotes a _root_.Uniform2754.DirectKernel.missing row. Every other number may be used as an address. -/
def quoteAt (data id : ℕ) := if id = 0 then 0 else _root_.Uniform2754.DirectKernel.slice 288 (id-1) data + 1

theorem quote_zero (data id : ℕ) : quoteAt data id = 0 ↔ id = 0 := by
  simp [quoteAt]

theorem quote_small (data id : ℕ) : quoteAt data id ≤ 2^288 := by
  unfold quoteAt
  split
  · exact Nat.zero_le _
  rw [_root_.Uniform2754.DirectKernel.slice,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

def Page.reprice (Q : Page) (data : ℕ) : Page :=
  ⟨fun i a w => quoteAt data (Q.fine i a w),fun i k => quoteAt data (Q.pool i k)⟩

def Store.reprice (S : Store) (data : ℕ) : Store :=
  {S with amount := fun g j => quoteAt data (S.amount g j),
          pool := fun i k => quoteAt data (S.pool i k)}

theorem Store.reprice_eq (S : Store) (n data : ℕ) :
    (S.reprice data).page n = (S.page n).reprice data := by
  unfold Store.page
  congr 1
  · funext i a w
    simp only [Store.read,Store.reprice]
    split <;> rename_i hyp <;> simp [hyp,quoteAt]
  funext i k
  simp only [Store.reprice]
  split <;> simp [quoteAt]

theorem Store.reprice_small (S : Store) (n data : ℕ) :
    ((S.reprice data).page n).Small := by
  rw [reprice_eq]
  exact ⟨fun _ _ _ => quote_small _ _, fun _ _ => quote_small _ _⟩

namespace Bank

def Sites (B : Bank) (V : Page) (site : ℕ → ℕ → ℕ) :=
  ∀ r < B.size, let L := 4*(B.total r+1)
    (∀ q < L, B.values V r q = site r q) ∧ B.holes r = _root_.Uniform2754.DirectKernel.missing L (site r)

instance (B : Bank) (V : Page) (site : ℕ → ℕ → ℕ) : Decidable (B.Sites V site) := by
  unfold Sites
  infer_instance

def fill (B : Bank) (site : ℕ → ℕ → ℕ) (data : ℕ) (r : ℕ) :=
  _root_.Uniform2754.DirectKernel.ascending B.bits (fun q => quoteAt data (site r q)) (4*(B.total r+1))

theorem transfer {B : Bank} {S : Store} {n : ℕ} {site : ℕ → ℕ → ℕ}
    (h : B.Sites (S.page n) site) (data : ℕ) {words : ℕ → ℕ}
    (agree : ∀ r < B.size, words r = B.fill site data r) :
    ({B with words := words} : Bank).Correct ((S.reprice data).page n) := by
  rw [Store.reprice_eq]
  intro r hr
  obtain ⟨he,hm⟩ := h r hr
  have same (q : ℕ) (hq : q < 4*(B.total r+1)) :
      B.values ((S.page n).reprice data) r q = quoteAt data (site r q) := by
    rw [←he q hq]
    unfold values entry Seed.gain
    split <;> rfl
  constructor
  · change words r = _root_.Uniform2754.DirectKernel.ascending B.bits (B.values ((S.page n).reprice data) r) (4*(B.total r+1))
    rw [agree r hr]
    rw [fill,_root_.Uniform2754.DirectKernel.ascending_eq,_root_.Uniform2754.DirectKernel.ascending_eq]
    exact Finset.sum_congr rfl fun q hq => by rw [same q (Finset.mem_range.mp hq)]
  change B.holes r = _root_.Uniform2754.DirectKernel.missing _ (B.values ((S.page n).reprice data) r)
  rw [hm]
  suffices ∀ m ≤ 4*(B.total r+1), _root_.Uniform2754.DirectKernel.missing m (site r) =
      _root_.Uniform2754.DirectKernel.missing m (B.values ((S.page n).reprice data) r) from this _ le_rfl
  intro m
  induction m with
  | zero => exact fun _ => rfl
  | succ m ih =>
    intro hl
    have prev := ih (by omega)
    simp only [_root_.Uniform2754.DirectKernel.missing,_root_.Uniform2754.DirectKernel.flags,same m hl,beq_iff_eq,quote_zero] at prev ⊢
    rw [prev]

#print axioms transfer
end Bank
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
