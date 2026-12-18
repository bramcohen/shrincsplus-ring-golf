import Alias29Concrete
namespace Alias29.SearchCost
open Finset BigOperators ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage Alt131
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
noncomputable section

def allowed (N C K t : ℕ) (s : Finset ℕ) (x : ℕ) : Bool :=
  decide (x < K*C*N ∧ x/N%C = t ∧ x%N ∈ s)

theorem card_allowed {N C K t : ℕ} (hN : 0 < N) (ht : t < C) (hK : K*C*N ≤ 2^144)
    (s : Finset ℕ) (hs : ∀ n ∈ s, n < N) :
    #{x : Fin (2^144) | allowed N C K t s x.val} = K*s.card := by
  let f (p : ℕ × ℕ) := (p.1*C+t)*N+p.2
  have split (p : ℕ × ℕ) (hp : p ∈ range K ×ˢ s) :
      f p < K*C*N ∧ f p / N % C = t ∧ f p % N = p.2 ∧ f p / N / C = p.1 := by
    obtain ⟨a,b⟩ := mem_product.mp hp
    have u := hs p.2 b
    have c : 0 < C := by omega
    have d : p.1*C+t < K*C := by
      have := Nat.mul_le_mul_right C (Nat.succ_le_of_lt (mem_range.mp a))
      rw [Nat.succ_mul] at this;omega
    have e : f p / N = p.1*C+t := by
      unfold f; rw [Nat.mul_comm _ N, Nat.mul_add_div hN,Nat.div_eq_of_lt u,Nat.add_zero]
    rw [e]
    refine ⟨?_,?_,?_,?_⟩
    · have := Nat.mul_le_mul_right N d
      rw [Nat.succ_mul] at this;unfold f;omega
    · rw [Nat.mul_comm _ C,Nat.mul_add_mod,Nat.mod_eq_of_lt ht]
    · unfold f; rw [Nat.mul_comm _ N,Nat.mul_add_mod,Nat.mod_eq_of_lt u]
    · rw [Nat.mul_comm _ C,Nat.mul_add_div c,Nat.div_eq_of_lt ht,Nat.add_zero]
  let g (p : ℕ × ℕ) : Fin (2^144) := ⟨f p % 2^144,Nat.mod_lt _ (by positivity)⟩
  have gv (p : ℕ × ℕ) (hp : p ∈ range K ×ˢ s) : (g p).val = f p :=
    Nat.mod_eq_of_lt ((split p hp).1.trans_le hK)
  have inj : Set.InjOn g (↑(range K ×ˢ s)) := by
    intro p hp q hq e
    have d := congrArg Fin.val e
    rw [gv _ hp,gv _ hq] at d
    exact Prod.ext (by rw [←(split p hp).2.2.2,←(split q hq).2.2.2,d])
      (by rw [←(split p hp).2.2.1,←(split q hq).2.2.1,d])
  have eq : (univ.filter (fun x : Fin (2^144) => allowed N C K t s x.val)) = (range K ×ˢ s).image g := by
    ext x
    simp only [mem_filter,mem_univ,true_and,allowed,decide_eq_true_eq,mem_image]
    constructor
    · rintro ⟨hx,tx,sx⟩
      have c : 0 < C := by omega
      have b : x.val / N / C < K := by
        rw [Nat.div_lt_iff_lt_mul c,Nat.div_lt_iff_lt_mul hN];exact hx
      have hp : (x.val/N/C,x.val%N) ∈ range K ×ˢ s := mem_product.mpr ⟨mem_range.mpr b,sx⟩
      refine ⟨_,hp,Fin.ext ?_⟩
      rw [gv _ hp]
      change (x.val/N/C*C+t)*N+x.val%N=x.val
      rw [←tx,Nat.div_add_mod' _ _,Nat.div_add_mod' _ _]
    · rintro ⟨p,hp,rfl⟩
      rw [gv _ hp,(split p hp).2.2.1]
      exact ⟨(split p hp).1,(split p hp).2.1,(mem_product.mp hp).2⟩
  rw [eq,card_image_of_injOn inj,card_product,card_range]

def gate (l t : ℕ) (s : Finset ℕ) (v : Ans) :=
  allowed (NX l) (CT l) KH t s (v.toNat % 2^144)

theorem gate_mean {i t : ℕ} (hi : i < 7) (ht : t < CT (layer i)) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n < NX (layer i)) :
    (𝔼 v, if gate (layer i) t s v then (1:ℝ) else 0) = ((KH*s.card : ℕ) : ℝ)/Tt := by
  let l := layer i
  have hl : l < 4 := by unfold l layer;split <;> omega
  have hN : 0 < NX l := Nat.pos_of_mul_pos_left (carries l hl).1
  have hK : KH*CT l*NX l ≤ 2^144 := by have := (carries l hl).2.2.2;omega
  let R := Fin (2^144)
  let vals : Finset R := univ.filter (fun x => allowed (NX l) (CT l) KH t s x.val)
  have hv : vals.card = KH * s.card := card_allowed hN ht hK s hs
  let e : Fin (2^112) × R ≃ Ans :=
    (finProdFinEquiv.trans (finCongr (show 2^112*2^144 = (2:ℕ)^256 by decide))).trans
      BitVec.equivFin.symm.toEquiv
  have c : (univ.filter (fun v : Ans => gate l t s v)).card = #(univ (α:=Fin (2^112)) ×ˢ vals) := by
    refine (card_equiv e fun x => ?_).symm
    have hn : (e x).toNat = x.2.val + 2^144*x.1.val := rfl
    rw [mem_product,mem_filter,mem_filter]
    simp only [mem_univ,gate,hn,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.2.isLt,true_and]
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_boole,c,card_product,card_univ,
    Fintype.card_fin,hv,card_ans,Tt]
  push_cast
  ring

theorem gate_hit {i t : ℕ} (hi : i < 7) (ht : t < CT (layer i)) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n < NX (layer i)) (hc : s.card = NS (layer i)) : Hit i (gate (layer i) t s) := by
  rw [Hit,gate_mean hi ht s hs,hc]

#print axioms gate_hit
end
end Alias29.SearchCost
