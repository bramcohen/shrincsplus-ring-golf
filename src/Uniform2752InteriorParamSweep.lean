import Uniform2752InteriorParamAmount
import Uniform2752InteriorHistoryOrder

/-! The nonhead price includes initial exits. See InteriorSeeded2752. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Histories
open Finset Labels Labels.Replay Uniform2752InteriorBandRates
open Sieve.Large.Direct.Frame BandSites BandOrder
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (reaches)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {ι ρ Ω Λ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ] [Fintype Λ]
    {M : Model ι ρ} {I : Finset ρ} {b : ι → ℚ} (D : M.Histories I Ω Λ)

def seededSite {c : ρ → Conf ι} {rank : ι → ℕ} {y : ι} {f : ι → Λ}
    (J : Inputs) (k : Fin 3) (width : J.u = 16 ↔ k = 0)
    (blocks : Fin 9 → Finset Λ)
    (limit : Reentry.InteriorFold.Bands.adjusted k (fun i => (blocks i).card) ≤ J.e)
    (s z owner d : ℕ) (g triple : Bool) (hs : s ≤ 45) (guard : g = true → s = 44)
    (main sep : Λ → Option ι → Fresh.Exit)
    (record : ∀ l x t, main l (latest (M.U I c) rank y f l) = some (x,t) →
      ∀ i : Fin 9, t / 4 = i.val → l ∈ blocks i)
    (lag : ∀ l x t, main l (latest (M.U I c) rank y f l) = some (x,t) →
      reaches x (s-(t+1)) z → (if g then 9 else 10) ≤ s-(t+1))
    (hj : J.j ≤ 27) (l₀ : Λ)
    (only : ∀ l, l ≠ l₀ → sep l (latest (M.U I c) rank y f l) = none)
    (near : ∀ x t, sep l₀ (latest (M.U I c) rank y f l₀) = some (x,t) →
      ∃ i, i ≤ 5 ∧ (triple = true → i ≤ 1) ∧ t = J.j+i+1 ∧
        (reaches x (s-(J.j+i+2)) z → (if g then 9 else 10) ≤ s-(J.j+i+2)))
    (hu : 2 ≤ J.u) (live : 1024 < J.u * 2^s) (hw : owner < J.u) (hz : z < 2049)
    (E : Finset Λ) (enough : d ≤ E.card)
    (bill : b y = max (value (Uniform2752InteriorBandRates.basic J.u (Fintype.card Λ) s) - d) 0 +
      ((extra J s g : ℚ) + exitUnit triple (s-J.j)))
    (hit : ∀ a : D.Ext c, agrees (M.U I c) rank y f (D.labs c a) →
      let l := D.labs c a y
      let r := latest (M.U I c) rank y (D.labs c a) l
      l ∉ E ∧ Fresh.Priced J.u owner s z (D.base a.val.1 y) (main l r) (sep l r)) :
    D.Local b c rank y f :=
  .inr ⟨J.u,s,owner,z,d,E,_,main,sep,hu,Fintype.card_pos_iff.mpr ⟨l₀⟩,
    live,hw,hz,enough,bill,
    Fresh.allowance J k width blocks limit s z g triple hs guard
      (fun l => main l (latest (M.U I c) rank y f l))
      (fun l => sep l (latest (M.U I c) rank y f l)) record lag hj l₀ only near,hit⟩

def sweep {n : ℕ} (j : Slot) (role : ι → Role) (tag : ι → Fin n)
    (inj : Function.Injective tag) (den : M.B = 2048)
    (link : ∀ c, M.ok I c → ∀ a : D.Ext c, ∀ y ∈ (D.src a.val.1).heads,
      let x := (D.src a.val.1).tail y
      let r := sweepRank j role tag
      x ∈ M.U I c ∧ r x < r y ∧ D.labs c a x = D.labs c a y ∧
        ∀ t ∈ M.U I c, r x < r t → r t < r y → D.labs c a t ≠ D.labs c a y)
    (sites : ∀ c, M.ok I c → ∀ y ∈ M.U I c, (∀ t ∈ I, (c t).2 y = none) →
      ∀ f, (∃ a : D.Ext c, agrees (M.U I c) (sweepRank j role tag) y f (D.labs c a)) →
        Nonempty (D.Local b c (sweepRank j role tag) y f)) :
    D.Geometry b where
  den := den
  rank _ := sweepRank j role tag
  inj _ _ := rank_inj j role tag inj.injOn
  last c ok a y hy := by
    obtain ⟨mem,lt,lab,clear⟩ := link c ok a y hy
    exact latest_eq (rank_inj j role tag inj.injOn) mem lt lab clear
  site := sites

#print axioms seededSite
#print axioms sweep
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Histories
