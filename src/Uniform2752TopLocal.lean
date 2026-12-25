import Uniform2752Protected
import Uniform2752Bits
import Alias29PortSignerScan
set_option autoImplicit false
namespace Uniform2752.TopTape
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Caps
open Alias29.Shortage Uniform2752.Residues Uniform2752.Protected Finset
open Uniform2752.Clash (Limb limb residue)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def label (b : ℕ) (x : Node) : Fin (2^b) :=
  if h : b = 6 then ⟨x.toNat % 56, by subst b; omega⟩ else rsd b x

def Local (b n T : ℕ) (p : ℝ) : Prop :=
  ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (U I J : Finset γ),
    Disjoint I J → I ⊆ U → J ⊆ U → n ≤ #I → n ≤ #J → #U ≤ 4*n →
      pr (fun h : γ → Ans => cntU (label b) U I J (fun x => merkleNodeOf (h x)) < T) ≤ p

theorem ordinary {b n T : ℕ} {p : ℝ} (hb : b ≤ 120) (hx : b ≠ 6)
    (c : jt (1/2^126) b n T ≤ p) : Local b n T p := by
  intro γ _ _ U I J hd hI hJ hn hm hM
  have e : label b = rsd b := by funext x; simp [label,hx]
  rw [e]
  exact (node_raw merkleNodeOf _ share_merkle (rsd b) (bal_rsd hb)
    U I J hd hI hJ hn hm hM (pE b n T) (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))).trans c

theorem fromBits {γ : Type} [Fintype γ] [DecidableEq γ] {m b n t : ℕ}
    (pos : 0 < m) (lab : ∀ x, (label b x).val = x.toNat % m)
    (A B : Finset γ) (hd : Disjoint A B) (ha : n ≤ #A) (hb : n ≤ #B) :
    pr (fun h : γ → Ans => cntS (fun v => label b (merkleNodeOf v)) A B h < t)
      ≤ Failed 120 m n t pos := by
  let e : (γ → Ans) ≃ (γ → Pad 120) × (γ → Limb 120) :=
    ((Equiv.refl γ).arrowCongr (bits 120 (by decide))).trans
      (Equiv.arrowProdEquivProdArrow γ (fun _ => Pad 120) (fun _ => Limb 120))
  have same : ∀ h : γ → Ans, cntS (fun v => label b (merkleNodeOf v)) A B h =
      cntS (matchLabel (2^64) 120 m pos) A B (e h).2 := by
    intro h
    unfold cntS
    congr 1
    ext z
    simp only [mem_filter,Fin.ext_iff,lab,matchLabel,residue]
    change (_ ∧ _) ↔ (_ ∧
      (limb (2^64) 120 (bits 120 (by decide) (h z.1)).2).val % m =
      (limb (2^64) 120 (bits 120 (by decide) (h z.2)).2).val % m)
    rw [same120,same120]
  rw [pr_congr (Q:=fun h => cntS (matchLabel (2^64) 120 m pos) A B (e h).2 < t)
    (fun h => by rw [same])]
  let Q := fun h => cntS (matchLabel (2^64) 120 m pos) A B h < t
  exact (pr_equiv e (fun z => Q z.2)).le.trans
    ((pr_snd Q).le.trans (subsetCount pos A B hd ha hb))

theorem mixed {m b n t : ℕ} (pos : 0 < m) (lab : ∀ x, (label b x).val = x.toNat % m)
    (small : n ≤ 1492)
    (d : Failed 120 m n t pos ≤ 4093 / 2^(140+12))
    (d' : Failed 120 m (n-2) t pos ≤ 4093 / 2^(100+12)) :
    Local b n t (1/2^140) := by
  intro γ _ _ U I J hd hI hJ hn hm hM
  refine (protectedCount merkleNodeOf _ share_merkle (label b) U I J hd hI hJ hn hm hM
    _ _ (by positivity : (0:ℝ) ≤ 4093 / 2^(100+12))
    (fun A B e x y => (fromBits pos lab A B e x y).trans d)
    (fun A B e x y => (fromBits pos lab A B e x y).trans d')).trans ?_
  have h : ((4*n:ℕ):ℝ) ≤ 5968 := by exact_mod_cast (show 4*n ≤ 5968 by omega)
  calc
    _ ≤ (4093:ℝ) / 2^(140+12) + 5968^2 * ((1/2^126) * (4093 / 2^(100+12))) +
        5968^4 * (1/2^126)^2 := by gcongr
    _ ≤ _ := by norm_num
#print axioms ordinary
#print axioms fromBits
#print axioms mixed
end
end Uniform2752.TopTape
