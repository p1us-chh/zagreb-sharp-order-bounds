module
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

namespace Zagreb

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def order (_G : SimpleGraph V) : ℕ := Fintype.card V

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def size : ℕ := G.edgeFinset.card
def M1 : ℕ := ∑ v : V, G.degree v ^ 2

def edgeProd : Sym2 V → ℕ :=
  Sym2.lift ⟨fun a b => G.degree a * G.degree b, fun _ _ => Nat.mul_comm _ _⟩

def M2 : ℕ := ∑ e ∈ G.edgeFinset, edgeProd G e
def StrictCounterexample : Prop := size G * M1 G > order G * M2 G

def InRange : Prop :=
  G.Connected ∧ (∀ v, 2 ≤ G.degree v ∧ G.degree v ≤ 5) ∧
    (∃ v, G.degree v = 2) ∧ (∃ v, G.degree v = 5)

def IsBipartite : Prop := ∃ c : V → Bool, ∀ u v, G.Adj u v → c u ≠ c v

def IsBridgeless : Prop := ∀ e ∈ G.edgeFinset, (G.deleteEdges {e}).Connected

def IsBiconnected : Prop :=
  3 ≤ Fintype.card V ∧ ∀ v : V, (G.induce {u : V | u ≠ v}).Connected

/-- An unordered edge is present exactly when either orientation is listed and its ends differ. -/
def listedGraph {n : ℕ} (es : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u,v) ∈ es ∨ (v,u) ∈ es)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {n : ℕ} (es : List (Fin n × Fin n)) : DecidableRel (listedGraph es).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u,v) ∈ es ∨ (v,u) ∈ es)))

end Zagreb
