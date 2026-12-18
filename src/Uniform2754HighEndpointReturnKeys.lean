import Alias29CoverSteps
/-! Key lists with returns. With the return tiles R fixed, a realization's key list is fixed by
the keys off R (`strip`) once every mark on R copies the first or last of those keys
(`follows`, chosen by the side of its landing). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
variable {H : Type} [DecidableEq H]

def strip (R : Finset Tile) (xs : List (Mark H)) : List H :=
  (xs.filter (fun z => decide (forget z ∉ R))).map Mark.key

def pick (L : List H) (y : ℤ) : Option H := if y < 512 then L.getLast? else L.head?

def follows (R : Finset Tile) (L : List H) (xs : List (Mark H)) : Prop :=
  ∀ z ∈ xs, forget z ∈ R → some z.key = pick L z.x

theorem keysUnique (R : Finset Tile) (L : List H) :
    ∀ {xs ys : List (Mark H)}, xs.map forget = ys.map forget → strip R xs = strip R ys →
      follows R L xs → follows R L ys → xs = ys
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, f, _, _, _ => by simp at f
  | _ :: _, [], f, _, _, _ => by simp at f
  | x :: xs, y :: ys, f, s, hx, hy => by
    simp only [List.map_cons, List.cons.injEq] at f
    obtain ⟨f1,f2⟩ := f
    have fi : x.i = y.i := congrArg Prod.fst f1
    have fx : x.x = y.x := congrArg Prod.snd f1
    have tx : follows R L xs := fun z hz => hx z (List.mem_cons_of_mem _ hz)
    have ty : follows R L ys := fun z hz => hy z (List.mem_cons_of_mem _ hz)
    by_cases m : forget x ∈ R
    · have m' : forget y ∈ R := f1 ▸ m
      have kx := hx x (List.mem_cons_self ..) m
      have ky := hy y (List.mem_cons_self ..) m'
      rw [fx, ← ky] at kx
      have kk : x.key = y.key := Option.some.inj kx
      have s' : strip R xs = strip R ys := by
        simpa [strip, List.filter_cons, m, m'] using s
      have t := keysUnique R L f2 s' tx ty
      cases x; cases y
      simp_all
    · have m' : forget y ∉ R := f1 ▸ m
      simp only [strip, List.filter_cons, m, m', not_false_eq_true, decide_true,
        if_true, List.map_cons, List.cons.injEq] at s
      have t := keysUnique R L f2 s.2 tx ty
      cases x; cases y
      simp_all

theorem stripHead (R : Finset Tile) {xs rest : List (Mark H)} {x0 : Mark H}
    (hs : xs = x0 :: rest) (n : forget x0 ∉ R) : (strip R xs).head? = some x0.key := by
  subst hs
  simp [strip, List.filter_cons, n]

theorem stripLast (R : Finset Tile) {xs s1 : List (Mark H)} {hd : Mark H}
    (hs : xs = s1 ++ [hd]) (n : forget hd ∉ R) : (strip R xs).getLast? = some hd.key := by
  subst hs
  simp [strip, List.filter_append, n]
#print axioms keysUnique
#print axioms stripHead
#print axioms stripLast
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
