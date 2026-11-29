module
public import ZagrebLean.Target
public import ZagrebLean.LowerBounds
public import ZagrebLean.Witness46
public import ZagrebLean.Witness62
public import ZagrebLean.Witness73
public import ZagrebLean.Witness87
public import ZagrebLean.Witness93

@[expose] public section
namespace Zagreb
universe u

theorem connected_min_ge_46 : Target.connected_min_ge_46.{u} :=
  fun G => connected_bound G

theorem order46_has_bridge : Target.order46_has_bridge.{u} := by
  intro V _ _ G _ hr hs eq br
  have := bridgeless_bound G hr br hs
  omega

theorem bridgeless_min_ge_62 : Target.bridgeless_min_ge_62.{u} :=
  fun G => bridgeless_bound G

theorem order62_has_cut_vertex : Target.order62_has_cut_vertex.{u} := by
  intro V _ _ G _ hr _ hs eq bc
  have := biconnected_bound G hr bc hs
  omega

theorem bipartite_min_ge_73 : Target.bipartite_min_ge_73.{u} :=
  fun G => bipartite_bound G

theorem order73_bipartite_has_bridge : Target.order73_bipartite_has_bridge.{u} := by
  intro V _ _ G _ hr bi hs eq br
  have := bridgeless_bip_bound G hr br bi hs
  omega

theorem biconnected_min_ge_87 : Target.biconnected_min_ge_87.{u} :=
  fun G => biconnected_bound G

theorem bridgeless_bipartite_min_ge_93 : Target.bridgeless_bipartite_min_ge_93.{u} :=
  fun G => bridgeless_bip_bound G

theorem five_sharp_witnesses : Target.five_sharp_witnesses :=
  ⟨Witness46.sharp,Witness62.sharp,Witness73.sharp,Witness87.sharp,Witness93.sharp⟩

end Zagreb

#print axioms Zagreb.connected_min_ge_46
#print axioms Zagreb.order46_has_bridge
#print axioms Zagreb.bridgeless_min_ge_62
#print axioms Zagreb.order62_has_cut_vertex
#print axioms Zagreb.bipartite_min_ge_73
#print axioms Zagreb.order73_bipartite_has_bridge
#print axioms Zagreb.biconnected_min_ge_87
#print axioms Zagreb.bridgeless_bipartite_min_ge_93
#print axioms Zagreb.five_sharp_witnesses
