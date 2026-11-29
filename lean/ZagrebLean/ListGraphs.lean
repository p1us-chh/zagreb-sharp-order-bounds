module
public import ZagrebLean.Defs

@[expose] public section
namespace Zagreb
open Finset SimpleGraph
variable {n : ℕ}
abbrev Ends (n : ℕ) := Fin n × Fin n

def near (es : List (Ends n)) (v : Fin n) : List (Fin n) :=
  ((es.filter (fun p => p.1=v)).map Prod.snd) ++
    ((es.filter (fun p => p.2=v)).map Prod.fst)

def undirected (p : Ends n) := s(p.1,p.2)

theorem listed_degree (es : List (Ends n)) (loopless : ∀ p ∈ es, p.1 ≠ p.2) (v : Fin n) :
    (listedGraph es).degree v = (near es v).toFinset.card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp only [SimpleGraph.mem_neighborFinset, near, List.mem_toFinset, List.mem_append,
    List.mem_map, List.mem_filter]
  change (v ≠ u ∧ ((v,u) ∈ es ∨ (u,v) ∈ es)) ↔ _
  constructor
  · rintro ⟨_,h | h⟩
    · exact Or.inl ⟨(v,u),⟨h,by simp⟩,rfl⟩
    · exact Or.inr ⟨(u,v),⟨h,by simp⟩,rfl⟩
  · rintro (⟨⟨a,b⟩,⟨he,ha⟩,hb⟩ | ⟨⟨a,b⟩,⟨he,hb⟩,ha⟩)
    · have av : a=v := of_decide_eq_true ha
      change b=u at hb
      subst a; subst b
      exact ⟨loopless (v,u) he,Or.inl he⟩
    · have bv : b=v := of_decide_eq_true hb
      change a=u at ha
      subst a; subst b
      exact ⟨(loopless (u,v) he).symm,Or.inr he⟩

theorem listed_edges (es : List (Ends n)) (loopless : ∀ p ∈ es, p.1 ≠ p.2) :
    (listedGraph es).edgeFinset=(es.map undirected).toFinset := by
  ext ⟨u,v⟩
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, List.mem_toFinset, List.mem_map]
  change (u≠v ∧ ((u,v) ∈ es ∨ (v,u) ∈ es)) ↔ _
  constructor
  · rintro ⟨_,h | h⟩
    · exact ⟨_,h,rfl⟩
    · exact ⟨_,h,Sym2.eq_swap⟩
  · rintro ⟨⟨a,b⟩,h,he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨loopless _ h,Or.inl h⟩
    · exact ⟨(loopless _ h).symm,Or.inr h⟩

theorem listed_sum (es : List (Ends n)) (hn : (es.map undirected).Nodup) (f : Sym2 (Fin n) → ℕ) :
    ∑ e ∈ (es.map undirected).toFinset, f e = (es.map fun p => f (undirected p)).sum := by
  induction es with
  | nil => simp
  | cons p es ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    simp [Finset.sum_insert,hn.1,ih hn.2]

theorem listed_numbers (es : List (Ends n)) (d : Fin n → ℕ)
    (hl : ∀ p ∈ es, p.1≠p.2) (hn : (es.map undirected).Nodup)
    (hd : ∀ i, (near es i).toFinset.card=d i) :
    (∀ i, (listedGraph es).degree i = d i) ∧ size (listedGraph es) = es.length ∧
    M1 (listedGraph es) = ∑ i, (d i)^2 ∧
    M2 (listedGraph es) = (es.map fun p => d p.1*d p.2).sum := by
  have deg (i) := (listed_degree es hl i).trans (hd i)
  refine ⟨deg, ?_, ?_, ?_⟩
  · unfold size
    rw [listed_edges es hl,List.toFinset_card_of_nodup hn,List.length_map]
  · simp only [M1,deg]
  · unfold M2
    rw [listed_edges es hl,listed_sum es hn]
    congr 1
    apply List.map_congr_left
    intro p _
    change (listedGraph es).degree p.1 * (listedGraph es).degree p.2 = _
    rw [deg,deg]

theorem listed_coloring (es : List (Ends n)) (c : Fin n → Bool)
    (h : ∀ p ∈ es, c p.1≠c p.2) : IsBipartite (listedGraph es) := by
  refine ⟨c,fun u v huv => ?_⟩
  rcases huv.2 with h' | h'
  · exact h _ h'
  · exact (h _ h').symm

end Zagreb
