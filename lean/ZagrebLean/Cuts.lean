module
public import ZagrebLean.Profile

@[expose] public section
namespace Zagreb
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def crosses (p : V → Bool) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => decide (p u ≠ p v), fun _ _ => by simp [ne_comm]⟩

def boundary (p : V → Bool) := G.edgeFinset.filter fun e => crosses p e = true

omit [DecidableEq V] in
theorem boundary_mem {p : V → Bool} {u v : V} :
    s(u,v) ∈ boundary G p ↔ G.Adj u v ∧ p u ≠ p v := by simp [boundary, crosses]

theorem reachable_const {W : Type*} {H : SimpleGraph W} {a b : W} (r : H.Reachable a b)
    (p : W → Bool) (h : ∀ i j, H.Adj i j → p i = p j) : p a = p b := by
  obtain ⟨w⟩ := r
  induction w with
  | nil => rfl
  | cons e _ ih => exact (h _ _ e).trans ih

omit [DecidableEq V] in
theorem cut_pos (h : G.Connected) (p : V → Bool) {a b} (hab : p a ≠ p b) :
    0 < (boundary G p).card := by
  apply card_pos.mpr
  by_contra none
  apply hab
  apply reachable_const (h.preconnected a b) p
  intro i j hij
  by_contra hne
  exact none ⟨_, (boundary_mem G).mpr ⟨hij,hne⟩⟩

omit [DecidableEq V] in
theorem no_single_bridgecut (hb : IsBridgeless G) (p : V → Bool) :
    (boundary G p).card ≠ 1 := by
  intro hc
  obtain ⟨⟨i,j⟩,one⟩ := card_eq_one.mp hc
  have mem : s(i,j) ∈ boundary G p := by rw [one]; simp
  obtain ⟨adj,diff⟩ := (boundary_mem G).mp mem
  apply diff
  apply reachable_const ((hb s(i,j) (by simpa using adj)).preconnected i j) p
  intro a b hab
  obtain ⟨ab,avoid⟩ := deleteEdges_adj.mp hab
  by_contra neq
  have h := (boundary_mem G).mpr ⟨ab,neq⟩
  rw [one, mem_singleton] at h
  exact avoid (Set.mem_singleton_iff.mpr h)

theorem no_single_vertexcut (hr : InRange G) (hb : IsBiconnected G) (p : V → Bool) :
    (boundary G p).card ≠ 1 := by
  classical
  intro hc
  obtain ⟨⟨i,j⟩,one⟩ := card_eq_one.mp hc
  have mem : s(i,j) ∈ boundary G p := by rw [one]; simp
  obtain ⟨adj,diff⟩ := (boundary_mem G).mp mem
  have unique {a b : V} (ab : G.Adj a b) (ne : p a ≠ p b) : s(a,b)=s(i,j) := by
    have h := (boundary_mem G).mpr ⟨ab,ne⟩
    simpa [one] using h
  have other : ∃ w, G.Adj i w ∧ w ≠ j := by
    by_contra! h
    have sub : G.neighborFinset i ⊆ {j} := by
      intro w hw
      exact mem_singleton.mpr (h w (by simpa using hw))
    have bound := card_le_card sub
    rw [card_singleton, card_neighborFinset_eq_degree] at bound
    have := (hr.2.1 i).1
    omega
  obtain ⟨w,iw,wj⟩ := other
  have same : p i=p w := by
    by_contra h
    have he := unique iw h
    have hm : w ∈ s(i,j) := he ▸ Sym2.mem_mk_right i w
    rcases Sym2.mem_iff.mp hm with hi | hj
    · exact iw.ne hi.symm
    · exact wj hj
  let S := {v : V | v ≠ i}
  let a : S := ⟨w,iw.ne.symm⟩
  let b : S := ⟨j,adj.ne.symm⟩
  have path := (hb.2 i).preconnected a b
  have eq := reachable_const path (fun v : S => p v.val) (by
    intro u v huv
    by_contra huv'
    have he := unique (show G.Adj u.val v.val from huv) huv'
    have hm : i ∈ s(u.val,v.val) := he ▸ Sym2.mem_mk_left i j
    rcases Sym2.mem_iff.mp hm with h | h
    · exact u.property h.symm
    · exact v.property h.symm)
  exact diff (same.trans eq)

omit [DecidableEq V] in
theorem cut_formula (test : Fin 4 → Bool) (w : Fin 10 → ℕ)
    (hw : ∀ i j, (if test i ≠ test j then 1 else 0) = w (pairType i j)) :
    (boundary G (fun v => test (degreeTag G v))).card = ∑ k, eCount G k * w k := by
  let f := fun e => if crosses (fun v => test (degreeTag G v)) e = true then 1 else 0
  have h := edge_linear G f w (by intro u v _; simpa [f,crosses] using hw (degreeTag G u) (degreeTag G v))
  simpa [f,boundary] using h

def third : Fin 4 → Bool := ![false,true,false,false]
def hubs : Fin 4 → Bool := ![true,false,false,true]

omit [DecidableEq V] in
theorem cut_third : (boundary G (fun v => third (degreeTag G v))).card =
    (profile G).a+(profile G).c+(profile G).d := by
  have h := cut_formula G third ![0,1,0,0,0,1,1,0,0,0] (by decide)
  simpa [sum10, profile] using h

omit [DecidableEq V] in
theorem cut_hubs (z : (profile G).e45=0) : (boundary G (fun v => hubs (degreeTag G v))).card =
    (profile G).a+(profile G).b+(profile G).d := by
  have h := cut_formula G hubs ![0,1,1,0,0,0,1,0,1,0] (by decide)
  change eCount G 8=0 at z
  simpa [sum10,profile,z] using h

omit [DecidableEq V] in
theorem edge_count_pos {u v : V} (h : G.Adj u v) :
    0 < eCount G (pairType (degreeTag G u) (degreeTag G v)) :=
  card_pos.mpr ⟨s(u,v), mem_filter.mpr ⟨by simpa using h,rfl⟩⟩

omit [DecidableEq V] in
theorem has_third (inc : (profile G).Inc) (pos : (profile G).Violates) :
    ∃ v, degreeTag G v=1 := by
  have hy := ((profile G).budget inc pos).2.1
  have row := inc.2.1
  have nv : 0 < (profile G).n3 := by omega
  obtain ⟨v,hv⟩ := card_pos.mp nv
  exact ⟨v,(mem_filter.mp hv).2⟩

omit [DecidableEq V] in
theorem positive_cuts (hr : InRange G) (inc : (profile G).Inc) (pos : (profile G).Violates)
    (z : (profile G).e45=0) :
    0 < (profile G).a+(profile G).c+(profile G).d ∧
    0 < (profile G).a+(profile G).b+(profile G).d := by
  obtain ⟨v,hv⟩ := has_third G inc pos
  obtain ⟨u,hu⟩ := hr.2.2.1
  have tag : degreeTag G u=0 := by simp [degreeTag,hu]
  rw [← cut_third G, ← cut_hubs G z]
  exact ⟨cut_pos G hr.1 _ (a:=v) (b:=u) (by simp [hv,tag,third]),
    cut_pos G hr.1 _ (a:=v) (b:=u) (by simp [hv,tag,hubs])⟩

omit [DecidableEq V] in
/-- With one degree-four vertex, every route from the cubic vertices to a
degree-two vertex passes through it if the 23 and 35 cells are empty. -/
theorem unique_four_cut (hr : InRange G) (inc : (profile G).Inc) (pos : (profile G).Violates)
    (h4 : (profile G).n4=1) (ha : (profile G).a=0) (hd : (profile G).d=0) :
    ¬ IsBiconnected G := by
  classical
  intro hb
  change (univ.filter (fun v => degreeTag G v=2)).card=1 at h4
  obtain ⟨w,hw⟩ := card_eq_one.mp h4
  have only4 {v : V} : degreeTag G v=2 ↔ v=w := by
    have mem := Finset.ext_iff.mp hw v
    simpa using mem
  obtain ⟨t,ht⟩ := has_third G inc pos
  obtain ⟨u,hu⟩ := hr.2.2.1
  have hut : degreeTag G u=0 := by simp [degreeTag,hu]
  let U := {v : V | v ≠ w}
  let t' : U := ⟨t, fun h => by have := only4.mpr h; omega⟩
  let u' : U := ⟨u, fun h => by have := only4.mpr h; omega⟩
  have eq := reachable_const ((hb.2 w).preconnected t' u')
    (fun v : U => third (degreeTag G v.val)) (by
      intro i j hij
      by_contra diff
      have h := (by decide : ∀ k l : Fin 4, third k ≠ third l → k ≠ 2 → l ≠ 2 →
        pairType k l=1 ∨ pairType k l=6) _ _ diff
          (fun h => i.property (only4.mp h)) (fun h => j.property (only4.mp h))
      have cnt := edge_count_pos G (show G.Adj i.val j.val from hij)
      change eCount G 1=0 at ha
      change eCount G 6=0 at hd
      rcases h with h | h <;> rw [h] at cnt <;> omega)
  change third (degreeTag G t)=third (degreeTag G u) at eq
  simp [ht,hut,third] at eq

end Zagreb
