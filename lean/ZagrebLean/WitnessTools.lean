module
public import ZagrebLean.Target
public import ZagrebLean.Trees

@[expose] public section
namespace Zagreb

theorem explicit_of_numbers {n m f p : ℕ} (es : List (Ends n)) (d : Fin n → ℕ)
    (P : (G : SimpleGraph (Fin n)) → [DecidableRel G.Adj] → Prop)
    (cnt : (∀ i, (listedGraph es).degree i=d i) ∧ size (listedGraph es)=m ∧
      M1 (listedGraph es)=f ∧ M2 (listedGraph es)=p)
    (connected : (listedGraph es).Connected)
    (range : ∀ i, 2≤d i ∧ d i≤5) (two : ∃ i, d i=2) (five : ∃ i, d i=5)
    (gap : n*p<m*f) (extra : P (listedGraph es)) : Target.Explicit es P := by
  obtain ⟨deg,hm,hf,hp⟩ := cnt
  obtain ⟨u,hu⟩ := two
  obtain ⟨v,hv⟩ := five
  refine ⟨listedGraph es,inferInstance,rfl,⟨connected,?_,⟨u,(deg u).trans hu⟩,⟨v,(deg v).trans hv⟩⟩,?_,extra⟩
  · simpa only [deg] using range
  · simpa only [StrictCounterexample,hm,hf,hp,order,Fintype.card_fin] using gap

end Zagreb
