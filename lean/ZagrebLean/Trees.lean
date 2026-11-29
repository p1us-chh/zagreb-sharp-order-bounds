module
public import ZagrebLean.ListGraphs

@[expose] public section
namespace Zagreb
open SimpleGraph

theorem rooted_connected {V : Type*} (G : SimpleGraph V) (root : V) (rank : V → ℕ)
    (step : ∀ v, v≠root → ∃ u, G.Adj u v ∧ rank u < rank v) : G.Connected := by
  apply G.connected_iff_exists_forall_reachable.mpr
  refine ⟨root,?_⟩
  intro v
  induction v using (measure rank).wf.induction with
  | h v ih =>
    by_cases eq : v=root
    · subst v; exact .rfl
    · obtain ⟨u,edge,lt⟩ := step v eq
      exact (ih u lt).trans edge.reachable

structure Tree (n : ℕ) where
  root : Fin n
  parent : Fin n → Fin n
  rank : Fin n → ℕ

namespace Tree
variable {n : ℕ} (t : Tree n)

def Valid (G : SimpleGraph (Fin n)) :=
  ∀ v, v≠t.root → G.Adj (t.parent v) v ∧ t.rank (t.parent v) < t.rank v

def Leaf (z : Fin n) : Prop :=
  t.root≠z ∧ ∀ v, v≠t.root → v≠z → t.parent v≠z

def Avoid (e : Ends n) : Prop := ∀ v, v≠t.root →
  ¬ (t.parent v=e.1 ∧ v=e.2 ∨ t.parent v=e.2 ∧ v=e.1)

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Decidable (t.Valid G) :=
  inferInstanceAs (Decidable (∀ v, v≠t.root → G.Adj (t.parent v) v ∧ t.rank (t.parent v)<t.rank v))
instance (z) : Decidable (t.Leaf z) :=
  inferInstanceAs (Decidable (t.root≠z ∧ ∀ v, v≠t.root → v≠z → t.parent v≠z))
instance (e) : Decidable (t.Avoid e) :=
  inferInstanceAs (Decidable (∀ v, v≠t.root →
    ¬ (t.parent v=e.1 ∧ v=e.2 ∨ t.parent v=e.2 ∧ v=e.1)))

theorem connected {G} (ok : t.Valid G) : G.Connected :=
  rooted_connected G t.root t.rank fun v h => ⟨_,ok v h⟩

theorem delete_edge {G} (ok : t.Valid G) (p : Ends n) (safe : t.Avoid p) :
    (G.deleteEdges {undirected p}).Connected := by
  apply rooted_connected _ t.root t.rank
  intro v hv
  obtain ⟨h,lt⟩ := ok v hv
  refine ⟨t.parent v,deleteEdges_adj.mpr ⟨h,?_⟩,lt⟩
  intro bad
  exact safe v hv (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp bad))

theorem delete_vertex {G} (ok : t.Valid G) (z : Fin n) (safe : t.Leaf z) :
    (G.induce {u | u≠z}).Connected := by
  apply rooted_connected _ ⟨t.root,safe.1⟩ (fun v => t.rank v.val)
  intro v hv
  have ne : v.val≠t.root := fun h => hv (Subtype.ext h)
  obtain ⟨h,lt⟩ := ok v.val ne
  exact ⟨⟨_,safe.2 v.val ne v.property⟩,h,lt⟩
end Tree

theorem listed_bridgeless {n k : ℕ} (es : List (Ends n)) (ts : Fin k → Tree n)
    (valid : ∀ i, (ts i).Valid (listedGraph es)) (safe : ∀ p ∈ es, ∃ i, (ts i).Avoid p) :
    IsBridgeless (listedGraph es) := by
  rintro ⟨u,v⟩ he
  have h : (listedGraph es).Adj u v := by simpa using he
  rcases h.2 with huv | hvu
  · obtain ⟨i,hi⟩ := safe _ huv
    exact (ts i).delete_edge (valid i) (u,v) hi
  · obtain ⟨i,hi⟩ := safe _ hvu
    simpa [undirected,Sym2.eq_swap] using (ts i).delete_edge (valid i) (v,u) hi

theorem listed_biconnected {n k : ℕ} (es : List (Ends n)) (ts : Fin k → Tree n)
    (size : 3≤n) (valid : ∀ i, (ts i).Valid (listedGraph es))
    (safe : ∀ z, ∃ i, (ts i).Leaf z) : IsBiconnected (listedGraph es) := by
  refine ⟨by simpa using size,fun z => ?_⟩
  obtain ⟨i,h⟩ := safe z
  exact (ts i).delete_vertex (valid i) z h
end Zagreb
