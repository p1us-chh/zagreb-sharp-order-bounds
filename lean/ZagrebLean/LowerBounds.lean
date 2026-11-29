module
public import ZagrebLean.Colors
public import ZagrebLean.Minimization

@[expose] public section
namespace Zagreb
open Profile
private theorem cases46 {a b c d t : ℕ} (cap : 30*a+5*b+14*c+48*d≤34)
    (four : 4*t=b+c) (third : 0<a+c+d) :
    d=0 ∧ ((a=1 ∧ b=0 ∧ c=0) ∨ (a=0 ∧ b=3 ∧ c=1)) := by omega

private theorem cases73 {a b c d t : ℕ} (cap : 30*a+5*b+14*c+48*d≤54)
    (four : 4*t=b+c) (third : 0<a+c+d) (one : a+c+d ≠ 1)
    (two : a=0 → c=2 → d=0 → t=1 → False) :
    a=0 ∧ b=1 ∧ c=3 ∧ d=0 := by
  have aa : a≤1 := by omega
  have cc : c≤3 := by omega
  have tt : t≤2 := by omega
  have dd : d≤1 := by omega
  interval_cases a <;> interval_cases c <;> interval_cases t <;> interval_cases d <;> simp_all <;> omega

private theorem cases93 {a b c d t : ℕ} (cap : 30*a+5*b+14*c+48*d≤69)
    (four : 4*t=b+c) (third : 2≤a+c+d) (hub : 2≤a+b+d) :
    d=0 ∧ ((a=0 ∧ b=2 ∧ c=2) ∨ (a=2 ∧ b=0 ∧ c=0) ∨ (a=1 ∧ b=3 ∧ c=1) ∨ (a=0 ∧ b=6 ∧ c=2) ∨ (a=1 ∧ b=2 ∧ c=2) ∨ (a=0 ∧ b=5 ∧ c=3)) := by
  have aa : a≤2 := by omega
  have cc : c≤4 := by omega
  interval_cases a <;> interval_cases c <;> omega

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem connected_bound (hr : InRange G) (hs : StrictCounterexample G) : 46≤order G := by
  rw [graphOrder]
  by_contra! lt
  have I := graphInc G hr
  have S := graphViolates G hr hs
  obtain ⟨sp,four,_⟩ := sparse_of_order I S (by omega)
  have W := ((profile G).budget I S).2.2
  unfold Profile.W at W
  have cuts := positive_cuts G hr I S sp.2.2.1
  obtain ⟨hd,h | h⟩ := cases46 (a:=(profile G).a) (b:=(profile G).b)
    (c:=(profile G).c) (d:=(profile G).d) (by omega) four cuts.1
  · obtain ⟨a,b,c⟩ := h
    have r : 46 ≤ (profile G).n := row_bound I S sp hd 0 a b c
    omega
  · obtain ⟨a,b,c⟩ := h
    have r : 50 ≤ (profile G).n := row_bound I S sp hd 1 a b c
    omega

theorem bipartite_bound (hr : InRange G) (bi : IsBipartite G) (hs : StrictCounterexample G) :
    73≤order G := by
  rw [graphOrder]
  by_contra! lt
  have I := graphInc G hr
  have S := graphViolates G hr hs
  obtain ⟨sp,four,_⟩ := sparse_of_order I S (by omega)
  have W := ((profile G).budget I S).2.2
  unfold Profile.W at W
  have cuts := positive_cuts G hr I S sp.2.2.1
  obtain ⟨h1,h2,_⟩ := color_rules G hr bi sp
  obtain ⟨a,b,c,d⟩ := cases73 (a:=(profile G).a) (b:=(profile G).b)
    (c:=(profile G).c) (d:=(profile G).d) (by omega) four cuts.1 h1 h2
  have r : 73 ≤ (profile G).n := row_bound I S sp d 3 a b c
  omega

private theorem strong_bounds (hr : InRange G) (hs : StrictCounterexample G)
    (nosing : ∀ t : V → Bool, (boundary G t).card ≠ 1) (n : order G≤93) :
    62≤order G ∧ (87≤order G ∨ ¬ IsBiconnected G) ∧
    (93≤order G ∨ ¬ IsBipartite G ∨ ¬ IsBridgeless G) := by
  rw [graphOrder] at n ⊢
  have I := graphInc G hr
  have S := graphViolates G hr hs
  obtain ⟨sp,four,cap⟩ := sparse_of_order I S n
  obtain ⟨pct,pch⟩ := positive_cuts G hr I S sp.2.2.1
  have ct := nosing (fun v => third (degreeTag G v))
  have ch := nosing (fun v => hubs (degreeTag G v))
  rw [cut_third] at ct
  rw [cut_hubs G sp.2.2.1] at ch
  obtain ⟨d,choices⟩ := cases93 cap four (by omega) (by omega)
  rcases choices with h|h|h|h|h|h
  · obtain ⟨a,b,c⟩ := h
    have r : 62≤(profile G).n := row_bound I S sp d 2 a b c
    have h4 : (profile G).n4=1 := by omega
    exact ⟨r,Or.inr (unique_four_cut G hr I S h4 a d),
      Or.inr (Or.inl (fun bi => (color_rules G hr bi sp).2.1 a c d h4))⟩
  · obtain ⟨a,b,c⟩ := h
    have r : 87≤(profile G).n := row_bound I S sp d 4 a b c
    refine ⟨by omega,Or.inl r,?_⟩
    by_cases bi : IsBipartite G
    · exact Or.inr (Or.inr ((color_rules G hr bi sp).2.2 a b c d))
    · exact Or.inr (Or.inl bi)
  · obtain ⟨a,b,c⟩ := h
    have r : 93≤(profile G).n := row_bound I S sp d 5 a b c
    exact ⟨by omega,Or.inl (by omega),Or.inl (by omega)⟩
  · obtain ⟨a,b,c⟩ := h
    have r : 97≤(profile G).n := row_bound I S sp d 6 a b c
    exact ⟨by omega,Or.inl (by omega),Or.inl (by omega)⟩
  · obtain ⟨a,b,c⟩ := h
    have r : 106≤(profile G).n := row_bound I S sp d 7 a b c
    exact ⟨by omega,Or.inl (by omega),Or.inl (by omega)⟩
  · obtain ⟨a,b,c⟩ := h
    have r : 110≤(profile G).n := row_bound I S sp d 8 a b c
    exact ⟨by omega,Or.inl (by omega),Or.inl (by omega)⟩

theorem bridgeless_bound (hr : InRange G) (br : IsBridgeless G) (hs : StrictCounterexample G) :
    62≤order G := by
  by_contra! h
  have := (strong_bounds G hr hs (no_single_bridgecut G br) (by omega)).1
  omega

theorem biconnected_bound (hr : InRange G) (bc : IsBiconnected G) (hs : StrictCounterexample G) :
    87≤order G := by
  by_contra! h
  have := (strong_bounds G hr hs (no_single_vertexcut G hr bc) (by omega)).2.1.resolve_right (not_not_intro bc)
  omega

theorem bridgeless_bip_bound (hr : InRange G) (br : IsBridgeless G) (bi : IsBipartite G)
    (hs : StrictCounterexample G) : 93≤order G := by
  by_contra! h
  have a := (strong_bounds G hr hs (no_single_bridgecut G br) (by omega)).2.2
  rcases a with z | z | z
  · omega
  · exact z bi
  · exact z br

end Zagreb
