module
public import ZagrebLean.Cuts

@[expose] public section
namespace Zagreb
open Finset SimpleGraph

/-- On a properly colored edge, the first coordinate belongs to the true side. -/
def oriented (i j : Fin 4) (a b : Bool) : Fin 4 × Fin 4 :=
  if a=b then (min i j,max i j) else if a then (i,j) else (j,i)

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (col : V → Bool)

def orientedTag : Sym2 V → Fin 4 × Fin 4 :=
  Sym2.lift ⟨fun u v => oriented (degreeTag G u) (degreeTag G v) (col u) (col v),
    fun _ _ => (by decide : ∀ (i j : Fin 4) (a b : Bool), oriented i j a b=oriented j i b a) _ _ _ _⟩

def arc (i j : Fin 4) := fiberCount G.edgeFinset (orientedTag G col) (i,j)

theorem color_linear (f : Sym2 V → ℕ) (w : Fin 4 × Fin 4 → ℕ)
    (h : ∀ u v, G.Adj u v → f s(u,v)=w (orientedTag G col s(u,v))) :
    ∑ e ∈ G.edgeFinset, f e = ∑ i, ∑ j, arc G col i j * w (i,j) := by
  rw [← Fintype.sum_prod_type (f := fun k : Fin 4 × Fin 4 => arc G col k.1 k.2 * w k)]
  change _ = ∑ k, fiberCount G.edgeFinset (orientedTag G col) k * w k
  rw [← sum_by_type]
  apply sum_congr rfl
  rintro ⟨u,v⟩ he
  exact h _ _ (by simpa using he)

theorem edge_distribution (k : Fin 10) :
    eCount G k = ∑ i, ∑ j, arc G col i j * (if pairType i j=k then 1 else 0) := by
  let w (p : Fin 4 × Fin 4) := if pairType p.1 p.2=k then 1 else 0
  have h := color_linear G col (fun e => if edgeTag G e=k then 1 else 0) w (by
    intro u v _
    have t := (by decide : ∀ (i j : Fin 4) (a b : Bool),
      pairType i j=pairType (oriented i j a b).1 (oriented i j a b).2)
      (degreeTag G u) (degreeTag G v) (col u) (col v)
    exact congrArg (fun j : Fin 10 => if j=k then 1 else 0) t)
  simpa [eCount,fiberCount,w] using h

def onSide (k : Fin 4) (b : Bool) (i : Fin 4) (a : Bool) : ℕ :=
  if i=k ∧ a=b then 1 else 0

def sideCount (k : Fin 4) (b : Bool) :=
  (univ.filter (fun v => degreeTag G v=k ∧ col v=b)).card

theorem color_row [DecidableEq V] (hr : InRange G) (proper : ∀ u v, G.Adj u v → col u ≠ col v)
    (k : Fin 4) (b : Bool) :
    (k.val+2)*sideCount G col k b =
      ∑ i, ∑ j, arc G col i j * (if (if b then i else j)=k then 1 else 0) := by
  classical
  let f := fun v : V => onSide k b (degreeTag G v) (col v)
  have hv : ∑ v, G.degree v * f v = (k.val+2)*sideCount G col k b := by
    calc
      _ = ∑ v : V, if degreeTag G v=k ∧ col v=b then k.val+2 else 0 := by
        apply sum_congr rfl
        intro v _
        by_cases h : degreeTag G v=k ∧ col v=b
        · simp [f,onSide,h,degree_of_tag G hr v]
        · simp [f,onSide,h]
      _ = _ := by rw [← sum_filter]; simp [sideCount,Nat.mul_comm]
  rw [← hv, ← weighted_incidence]
  apply color_linear G col _ (fun p => if (if b then p.1 else p.2)=k then 1 else 0)
  intro u v huv
  exact (by decide : ∀ (k i j : Fin 4) (b a d : Bool), a ≠ d →
    onSide k b i a + onSide k b j d =
      (if (if b then (oriented i j a d).1 else (oriented i j a d).2)=k then 1 else 0))
    k _ _ b _ _ (proper u v huv)

def mixed (i : Fin 4) (a : Bool) : Bool := if a then decide (i=0) else decide (i=3)

theorem mixed_cut (proper : ∀ u v, G.Adj u v → col u ≠ col v) :
    (boundary G (fun v => mixed (degreeTag G v) (col v))).card =
    arc G col 0 0+arc G col 0 1+arc G col 0 2+arc G col 1 3+arc G col 2 3+arc G col 3 3 := by
  let w (p : Fin 4 × Fin 4) := if (p.1=0) = (p.2=3) then 0 else 1
  let f := fun e => if crosses (fun v => mixed (degreeTag G v) (col v)) e=true then 1 else 0
  have h := color_linear G col f w (by
    intro u v huv
    exact (by decide : ∀ (i j : Fin 4) (a b : Bool), a ≠ b →
      (if decide (mixed i a ≠ mixed j b)=true then 1 else 0)=w (oriented i j a b))
      _ _ _ _ (proper u v huv))
  simpa [sum4,w,f,boundary,Nat.add_assoc] using h

theorem color_rules [DecidableEq V] (hr : InRange G) (bi : IsBipartite G)
    (sp : (profile G).e22=0 ∧ (profile G).e44=0 ∧ (profile G).e45=0 ∧ (profile G).e55=0) :
    (profile G).a+(profile G).c+(profile G).d ≠ 1 ∧
    ((profile G).a=0 → (profile G).c=2 → (profile G).d=0 → (profile G).n4=1 → False) ∧
    ((profile G).a=2 → (profile G).b=0 → (profile G).c=0 → (profile G).d=0 → ¬ IsBridgeless G) := by
  obtain ⟨col,hcol⟩ := bi
  have E0 := edge_distribution G col 0
  have E1 := edge_distribution G col 1
  have E2 := edge_distribution G col 2
  have E5 := edge_distribution G col 5
  have E6 := edge_distribution G col 6
  have E7 := edge_distribution G col 7
  have E8 := edge_distribution G col 8
  have E9 := edge_distribution G col 9
  simp [sum4,pairType,Nat.add_assoc] at E0 E1 E2 E5 E6 E7 E8 E9
  have S10 := color_row G col hr hcol 1 true
  have S11 := color_row G col hr hcol 1 false
  have S20 := color_row G col hr hcol 2 true
  have S21 := color_row G col hr hcol 2 false
  simp [sum4] at S10 S11 S20 S21
  have balance :
      (arc G col 1 0 : ℤ)+arc G col 1 2+arc G col 1 3 -
        (arc G col 0 1+arc G col 2 1+arc G col 3 1 : ℤ) =
      3*((sideCount G col 1 true : ℤ)-sideCount G col 1 false) := by omega
  have row := (graphInc G hr).2.2.1
  simp only [profile] at row sp ⊢
  obtain ⟨z0,z7,z8,z9⟩ := sp
  constructor
  · intro h
    clear * - E1 E5 E6 balance h
    omega
  constructor
  · intro ha hc hd h4
    have side : sideCount G col 2 true=0 ∨ sideCount G col 2 false=0 := by omega
    rcases side with h | h <;> omega
  · intro ha hb hc hd br
    have one := no_single_bridgecut G br (fun v => mixed (degreeTag G v) (col v))
    rw [mixed_cut G col hcol] at one
    omega

end Zagreb
