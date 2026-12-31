import Uniform2754CallsChain
namespace Uniform2754.Calls.Wire
open Alias29.Shortage (Ans merkleNodeOf)
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
set_option maxHeartbeats 220000
set_option exponentiation.threshold 600
abbrev Key (m : ℕ) := (Fin 7 × Label) ⊕ Fin m
abbrev Packet := Fin (2^512)
structure Site (m : ℕ) where
 p : Position
 j : Fin 2
 i : Fin 256
 pair : Fin m → Ring
 fixed : ∀ a, (pair a).p = p ∧ (pair a).row = j ∧ (pair a).site = i
 degree : ∀ a, (pair a).degree = 7
 once : Function.Injective pair
 bound : m ≤ 2^129
variable {m : ℕ}
def quarters (p : Position) (i : Fin 256) (x y : Label) : Site 5 where
 p := p
 j := 1
 i := i
 pair n := quarter p i n x y
 fixed _ := ⟨rfl,rfl,rfl⟩
 degree _ := rfl
 once := fun _ _ e => congrArg Ring.nonce e
 bound := by decide
def halves (p : Position) (i : Fin 128) (xs : Fin m → Label × Label)
    (hx : Function.Injective xs) (hm : m ≤ 25) : Site m where
 p := p
 j := 0
 i := ⟨i.val,by omega⟩
 pair k := half p i (xs k).1 (xs k).2
 fixed _ := ⟨rfl,rfl,rfl⟩
 degree _ := rfl
 once := fun _ _ e => hx (Prod.ext (congrArg Ring.x e) (congrArg Ring.y e))
 bound := by omega
variable (s : Site m)
def Site.request : Key m → Ring
 | .inl (d,x) => unary s.p s.j s.i d x
 | .inr k => s.pair k
def Site.addr (u : Key m) : Packet := ⟨(s.request u).packet,(s.request u).bound⟩
theorem Site.distinct : Function.Injective s.addr := by
 intro a b h
 have e : s.request a = s.request b := Ring.unique (congrArg Fin.val h)
 have d := congrArg Ring.degree e
 cases a with
 | inl a =>
   cases b with
   | inl b =>
     apply congrArg Sum.inl
     exact Prod.ext (Fin.ext (congrArg (@Fin.val 8) d)) (congrArg Ring.x e)
   | inr b => simp [request,unary,s.degree,Fin.ext_iff] at d; omega
 | inr a =>
   cases b with
   | inl b => simp [request,unary,s.degree,Fin.ext_iff] at d; omega
   | inr b => exact congrArg Sum.inr (s.once e)
theorem Site.loc (a : Key m) :
  (s.request a).p = s.p ∧ (s.request a).row = s.j ∧ (s.request a).site = s.i := by
 cases a with
 | inl a => exact ⟨rfl,rfl,rfl⟩
 | inr a => exact s.fixed a
def divide : (Key m → Ans) ≃ Source m 7 where
 toFun h := (fun d x => h (.inl (d,x)),fun i => h (.inr i))
 invFun p := Sum.elim (fun a => p.1 a.1 a.2) p.2
 left_inv := by intro h; funext a; cases a <;> rfl
 right_inv := by intro p; rfl
def Site.read (h : Packet → Ans) : Column m 7 := sample s.bound 7 (divide (h ∘ s.addr))
private theorem uniformPull {V K P Ω B : Type}
  [Fintype V] [DecidableEq V] [Nonempty V] [Fintype K] [DecidableEq K]
  [Fintype P] [DecidableEq P] [Fintype Ω] [Fintype B]
  (e : K → P) (inj : Function.Injective e) (d : (K → V) ≃ Ω)
  (draw : Ω → B) (F : B → ℝ)
  (h : (𝔼 p, F (draw p)) = 𝔼 c, F c) :
  (𝔼 f : P → V, F (draw (d (f ∘ e)))) = 𝔼 c, F c := by
 have q := ex_pull (V:=V) id (fun v => by simp [filter_eq']) _ inj
  (fun f => F (draw (d f)))
 exact q.trans ((ex_equiv d (fun p => F (draw p))).trans h)
theorem Site.uniform (F : Column m 7 → ℝ) :
  (𝔼 h, F (s.read h)) = 𝔼 a, F a := by
 exact uniformPull s.addr s.distinct divide (sample s.bound 7) F
  (Rows.uniform _ (route_inj s.bound) 7 F)
#print axioms Site.uniform
end
end Uniform2754.Calls.Wire
