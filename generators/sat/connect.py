"""Wire layouts and checked rates to the direct recurrence."""
CENSUS = "Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census"
OPEN = f"open {CENSUS}\nopen _root_.Uniform2754.LateProduct\n"


def width(u):
    return {16:"(Or.inl rfl)",32:"(Or.inr (Or.inl rfl))",64:"(Or.inr (Or.inr rfl))"}[u]


def cases(first, limit, pred, label):
    if first:
        body = f"""
theorem {label} : ∀ k ≤ {limit}, {pred} false k 0 := by
  intro k hk
  interval_cases k
"""
        for k in range(limit+1):
            body += f"  · exact {label}false{k} 0 le_rfl\n"
    else:
        body = f"""
theorem {label} : ∀ i, ∀ k ≤ {limit}, ∀ d ≤ {limit}-k, {pred} i k d := by
  intro i k hk
  cases i <;> interval_cases k
"""
        for i in ("false","true"):
            for k in range(limit+1):
                body += f"  · exact {label}{i}{k}\n"
    return body


def reads(m):
    u,b = ((16,0),(16,1),(32,1),(64,1),(16,2),(16,8))[m]
    pred = f"proposed.Reads (cachedChannels {u} {b}) {512 if m else 640}"
    body = OPEN
    limit = 10 if m else 28
    for i in (("false","true") if m else ("false",)):
        for k in range(limit+1):
            body += f"""
theorem read{i}{k} : ∀ d ≤ {10-k if m else 0}, {pred} {i} {k} d := by decide +kernel
"""
    return body + cases(not m,limit,pred,"read")


def wire(n,u,b,m,common,base,bits,initial):
    body = OPEN + f"""open {common} {base}

theorem wired : ∀ i k d, LaneUsed {b} {n} i k d → plan.Wired (cachedChannels {u} {b}) i k d := by
  intro i k d h
  obtain ⟨size,use⟩ := h
"""
    if b:
        body += f"""  change k+d ≤ 10 at use
  exact Routing.wire (r := route) (F := Rates{m}.proposed) (R := cachedChannels {u} {b})
    (linked i k (by omega) d (by omega)) (Rates{m}.read i k (by omega) d (by omega))
"""
    else:
        body += """  change i = false ∧ d = 0 at use
  obtain ⟨rfl,rfl⟩ := use
  exact Routing.wire (r := route) (F := Rates0.proposed) (R := cachedChannels """+str(u)+""" 0)
    (linked k (by omega)) (Rates0.read k (by omega))
"""
    return body+f"    Rates{initial}.proposed {bits[min(b,4)]} {bits[b]} (route.word fresh)\n"


def step_proof(n,u,b,m,other,later):
    deps = ["Source", f"Rates{m}Read"]
    if m == 5:
        deps += ["LastPool"]
        pool = "lastPool"
        ok = f"lastPool_valid {u} (by decide) (by decide)"
    elif m:
        bank = ("","A","B","C","Middle")[m]
        deps += ["Pool"+bank]
        path = f"_root_.Uniform2754.DirectKernel.Lines.Pool{bank}"
        pool = f"packedPool {path}.words"
        ok = f"""poolLines_valid (u := {u}) (b := {b}) (n := {n}) (W := {path}.words)
      checked {width(u)} (by decide) (by decide) (by decide)
      ({path}.valid (by decide : {n} ≤ 28))"""
    invoice = "zero" if b < 8 else f"(N{n}Bills.invoice {b})"
    body = ""
    if b:
        body += f"""
def pooled := {pool}

theorem saved : cache.Saved pooled ({later}.current.page {n}) {u} {b} {n} := by decide +kernel
"""
    first = "(by intro h; contradiction)" if b else "(by intro _; decide +kernel)"
    body += f"""
theorem step (checked : Fast.FixedMatrices)
    (Q : Page) (h : Covers (unitSize {n}) Q ({later}.current.page {n})) :
    current.Bounded {n} (advance {u} {b} {n} (sourceDeck 28 {u} {b}) {invoice} Q) := by
  refine Jobs.close (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    h correct ({other}.page.store.reprice_small {n} {later}.money) {first}
    (usedChannels (u := {u}) (b := {b}) (n := {n}) checked {width(u)} (by decide) (by decide))
    wired allRows ?_ pools
"""
    if b:
        body += f"""  have valid : pooled.Valid (sourceDeck 28 {u} {b}) {n} :=
    {ok}
  exact Tail.covers saved valid {later}.full h current
"""
    else:
        body += """  intro i k hk c want
  rcases want with ⟨_,nz⟩ | rfl
  · exact (nz (by rfl)).elim
  rw [firstTail]
  exact Nat.zero_le _
"""
    return deps,body+"\n#print axioms step\n"


def shared_support():
    need = "_root_.Uniform2754.DirectKernel.required"
    lines = []
    for i in ("false","true"):
        for k in range(11):
            lines.append(f"""theorem support{i}{k} : ∀ d ≤ {10-k}, ∀ e ≤ d,
    {need} (4*({k}+d+1)) (Rates5.proposed {i} {k} d e) =
    {need} (4*({k}+d+1)) (Rates4.proposed {i} {k} d e) := by decide +kernel
""")
    return "\n".join(lines)
