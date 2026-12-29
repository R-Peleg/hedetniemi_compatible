/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import HedetniemiCompatible.Classification
import HedetniemiCompatible.Cone
import HedetniemiCompatible.Conjectures.Cone
import HedetniemiCompatible.Conjectures.EdgeCount
import HedetniemiCompatible.Conjectures.IndependenceTwo
import HedetniemiCompatible.Conjectures.Kneser
import HedetniemiCompatible.Conjectures.Pinning
import HedetniemiCompatible.Conjectures.Treewidth
import HedetniemiCompatible.CriticalSubgraphs
import HedetniemiCompatible.EdgeCount
import HedetniemiCompatible.EventualCones
import HedetniemiCompatible.ExpansionMeasures
import HedetniemiCompatible.ExplicitIncompatible
import HedetniemiCompatible.Hajos
import HedetniemiCompatible.Incompatible
import HedetniemiCompatible.Joins
import HedetniemiCompatible.Kneser
import HedetniemiCompatible.KneserDeletions
import HedetniemiCompatible.LargeGirth
import HedetniemiCompatible.Lists
import HedetniemiCompatible.Necessary
import HedetniemiCompatible.Obstructions
import HedetniemiCompatible.Parameters
import HedetniemiCompatible.RandomGraphs
import HedetniemiCompatible.Recursive
import HedetniemiCompatible.Repair
import HedetniemiCompatible.Selector
import HedetniemiCompatible.SharedHub
import HedetniemiCompatible.ShortCriteria
import HedetniemiCompatible.Sufficient
import HedetniemiCompatible.ThreeSets
import HedetniemiCompatible.Threshold

/-! Axiom audit. The build fails if a main theorem uses anything beyond Lean's three standard
axioms (in particular `sorry`). -/

set_option linter.style.whitespace false
set_option linter.style.longLine false

open HedetniemiCompatible

/-- info: 'HedetniemiCompatible.compatible_of_chromaticNumber_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_chromaticNumber_le_four

/-- info: 'HedetniemiCompatible.compatible_of_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_components

/-- info: 'HedetniemiCompatible.compatible_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_join

/-- info: 'HedetniemiCompatible.compatible_of_isClique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_isClique

/-- info: 'HedetniemiCompatible.colorable_of_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms colorable_of_hom

/-- info: 'HedetniemiCompatible.compatible_iff_forall_chromaticNumber_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_iff_forall_chromaticNumber_eq

/-- info: 'HedetniemiCompatible.compatible_iff_colorGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_iff_colorGraph

/-- info: 'HedetniemiCompatible.weaklyCompatible_iff_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms weaklyCompatible_iff_compatible

/-- info: 'HedetniemiCompatible.Compatible.exists_closed_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compatible.exists_closed_walk


/-- info: 'HedetniemiCompatible.sectional_of_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sectional_of_components

/-- info: 'HedetniemiCompatible.frozen_hubVertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms frozen_hubVertices

/-- info: 'HedetniemiCompatible.Frozen.insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Frozen.insert

/-- info: 'HedetniemiCompatible.compatible_of_rigid_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_rigid_components

/-- info: 'HedetniemiCompatible.compatible_join_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_join_complete

/-- info: 'HedetniemiCompatible.compatible_of_clique_neighbors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_clique_neighbors

/-- info: 'HedetniemiCompatible.Robust.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Robust.join

/-- info: 'HedetniemiCompatible.compatible_join_of_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_join_of_three

/-- info: 'HedetniemiCompatible.compatible_of_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_edges

/-- info: 'HedetniemiCompatible.compatible_of_turzik' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_turzik

/-- info: 'HedetniemiCompatible.Compatible.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compatible.product

/-- info: 'HedetniemiCompatible.compatible_of_frozen_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_frozen_components

/-- info: 'HedetniemiCompatible.compatible_of_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_skeleton

/-- info: 'HedetniemiCompatible.compatible_of_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_degree

/-- info: 'HedetniemiCompatible.Expanding.compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Expanding.compatible

/-- info: 'HedetniemiCompatible.compatible_of_spectralBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_spectralBound

/-- info: 'HedetniemiCompatible.exists_compatible_large_girth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_compatible_large_girth

/-- info: 'HedetniemiCompatible.no_finite_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_finite_basis

/-- info: 'HedetniemiCompatible.Expanding.cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Expanding.cone

/-- info: 'HedetniemiCompatible.SkeletonCondition.cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SkeletonCondition.cone

/-- info: 'HedetniemiCompatible.not_compatible_hajosSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_compatible_hajosSum

/-- info: 'HedetniemiCompatible.exists_critical_pinnedIncompatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_critical_pinnedIncompatible

/-- info: 'HedetniemiCompatible.exists_critical_not_compatible_containing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_critical_not_compatible_containing

/-- info: 'HedetniemiCompatible.exists_critical_not_compatible_clique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_critical_not_compatible_clique

/-- info: 'HedetniemiCompatible.not_compatible_of_hom_kneser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_compatible_of_hom_kneser

/-- info: 'HedetniemiCompatible.not_compatible_kneser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_compatible_kneser

/-- info: 'HedetniemiCompatible.not_compatible_kneser_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_compatible_kneser_three

/-- info: 'HedetniemiCompatible.exists_not_compatible_large_odd_girth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_not_compatible_large_odd_girth

/-- info: 'GraphCity.Pinned.pinnedIncompatible_blowup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Pinned.pinnedIncompatible_blowup

/-- info: 'GraphCity.Kneser.chromaticNumber_kneser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Kneser.chromaticNumber_kneser

/-- info: 'GraphCity.Tucker.octahedral_tucker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Tucker.octahedral_tucker

/-- info: 'HedetniemiCompatible.Robust.hasSelector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Robust.hasSelector

/-- info: 'HedetniemiCompatible.Expanding.hasSelector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Expanding.hasSelector

/-- info: 'HedetniemiCompatible.hasSelector_of_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasSelector_of_edges

/-- info: 'HedetniemiCompatible.compatible_join_top_of_hasSelector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_join_top_of_hasSelector

/-- info: 'HedetniemiCompatible.Compatible.join_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compatible.join_top

/-- info: 'HedetniemiCompatible.Compatible.join_robust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compatible.join_robust

/-- info: 'HedetniemiCompatible.compatible_join_of_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_join_of_four

/-- info: 'HedetniemiCompatible.compatible_join_four_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_join_four_three

/-- info: 'HedetniemiCompatible.compatible_join_top_of_unseparated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_join_top_of_unseparated

/-- info: 'HedetniemiCompatible.compatible_kneser_three_join_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_kneser_three_join_top

/-- info: 'HedetniemiCompatible.exists_compatible_cone_not_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_compatible_cone_not_compatible

/-- info: 'HedetniemiCompatible.compatible_kneser_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_kneser_two

/-- info: 'HedetniemiCompatible.compatible_kneser_two_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_kneser_two_join

/-- info: 'HedetniemiCompatible.pinnedIncompatible_iff_of_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinnedIncompatible_iff_of_frozen

/-- info: 'HedetniemiCompatible.compatible_hajosSum_of_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_hajosSum_of_frozen

/-- info: 'HedetniemiCompatible.compatible_hajosSum_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_hajosSum_iff

/-- info: 'HedetniemiCompatible.compatible_hajosSum_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_hajosSum_top_iff

/-- info: 'HedetniemiCompatible.exists_pinned_iff_exists_clique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_pinned_iff_exists_clique

/-- info: 'HedetniemiCompatible.Conjectures.JoinConjecture.coneConjecture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Conjectures.JoinConjecture.coneConjecture

/-- info: 'HedetniemiCompatible.Conjectures.compatible_cone_of_chromaticNumber_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Conjectures.compatible_cone_of_chromaticNumber_le_four

/-- info: 'HedetniemiCompatible.Conjectures.KneserConjecture.exists_join_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Conjectures.KneserConjecture.exists_join_top

/-- info: 'HedetniemiCompatible.Conjectures.compatible_of_independence_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Conjectures.compatible_of_independence_two

/-- info: 'HedetniemiCompatible.Conjectures.compatible_of_independence_two_of_card_le_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Conjectures.compatible_of_independence_two_of_card_le_eight

/-- info: 'HedetniemiCompatible.Conjectures.pinningConjecture_iff_cliqueConjecture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Conjectures.pinningConjecture_iff_cliqueConjecture

/-- info: 'GraphCity.BigFamily.exists_ultra_of_not_colorable_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.BigFamily.exists_ultra_of_not_colorable_four

/-- info: 'GraphCity.Selector.HasSelector.join_robust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Selector.HasSelector.join_robust

/-- info: 'GraphCity.Selector.HasSelector.join_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Selector.HasSelector.join_top

/-- info: 'GraphCity.Selector.hasSelector_of_isNClique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Selector.hasSelector_of_isNClique

/-- info: 'GraphCity.Selector.hasSelector_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Selector.hasSelector_three

/-- info: 'GraphCity.Selector.hasSelector_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Selector.hasSelector_four

/-- info: 'GraphCity.Kneser.connected_kneser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Kneser.connected_kneser

/-- info: 'GraphCity.Kneser.colorable_two_or_of_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Kneser.colorable_two_or_of_separation

/-- info: 'GraphCity.Kneser.hasSelector_kneser_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Kneser.hasSelector_kneser_two

/-- info: 'HedetniemiCompatible.compatible_join_top_iff_of_hasHub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_join_top_iff_of_hasHub

/-- info: 'HedetniemiCompatible.compatible_join_top_iff_product_of_hasHub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_join_top_iff_product_of_hasHub

/-- info: 'HedetniemiCompatible.compatible_join_top_of_hasHub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_join_top_of_hasHub

/-- info: 'HedetniemiCompatible.Compatible.colorGraph_colorable_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compatible.colorGraph_colorable_add

/-- info: 'HedetniemiCompatible.Compatible.join_top_of_hasHub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compatible.join_top_of_hasHub

/-- info: 'HedetniemiCompatible.Compatible.join_robust_of_hasHub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compatible.join_robust_of_hasHub

/-- info: 'HedetniemiCompatible.Compatible.cone_of_hasHub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compatible.cone_of_hasHub

/-- info: 'HedetniemiCompatible.exists_join_top_not_hasSelector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_join_top_not_hasSelector

/-- info: 'GraphCity.Selector.HasHub.hasSelector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Selector.HasHub.hasSelector

/-- info: 'GraphCity.Selector.HasSelector.of_join_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Selector.HasSelector.of_join_top

/-- info: 'GraphCity.Selector.not_hasSelector_of_sweep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Selector.not_hasSelector_of_sweep

/-- info: 'GraphCity.Selector.isSweep_shiftGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Selector.isSweep_shiftGraph

/-- info: 'GraphCity.Selector.exists_not_hasSelector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Selector.exists_not_hasSelector

/-- info: 'GraphCity.Shift.exists_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Shift.exists_shift

/-- info: 'GraphCity.Shift.not_colorable_shiftGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Shift.not_colorable_shiftGraph

/-- info: 'HedetniemiCompatible.compatible_join_top_of_cubic_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_join_top_of_cubic_le

/-- info: 'HedetniemiCompatible.compatible_of_clique_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_clique_join

/-- info: 'HedetniemiCompatible.exists_forall_compatible_join_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_forall_compatible_join_top

/-- info: 'HedetniemiCompatible.compatible_join_top_of_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_join_top_of_five

/-- info: 'HedetniemiCompatible.compatible_join_top_of_five_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_join_top_of_five_card

/-- info: 'HedetniemiCompatible.compatible_kneser_three_join_top_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_kneser_three_join_top_of_le

/-- info: 'HedetniemiCompatible.Compatible.join_top_of_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compatible.join_top_of_five

/-- info: 'HedetniemiCompatible.Compatible.of_not_compatible_join_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compatible.of_not_compatible_join_top

/-- info: 'HedetniemiCompatible.exists_compatible_not_hasSelector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_compatible_not_hasSelector

/-- info: 'GraphCity.ConeCode.colorGraph_join_top_colorable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.ConeCode.colorGraph_join_top_colorable

/-- info: 'GraphCity.ConeCode.colorGraph_join_top_colorable_of_separating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.ConeCode.colorGraph_join_top_colorable_of_separating

/-- info: 'GraphCity.ConeCode.colorGraph_join_top_colorable_of_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.ConeCode.colorGraph_join_top_colorable_of_hash

/-- info: 'GraphCity.ConeCode.colorGraph_four_join_top_colorable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.ConeCode.colorGraph_four_join_top_colorable

/-- info: 'GraphCity.ConeCode.colorGraph_join_top_colorable_of_cubic_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.ConeCode.colorGraph_join_top_colorable_of_cubic_le

/-- info: 'GraphCity.ConeCode.exists_colorGraph_join_top_colorable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.ConeCode.exists_colorGraph_join_top_colorable

/-- info: 'GraphCity.Hash.exists_separating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Hash.exists_separating

/-- info: 'GraphCity.Hash.exists_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Hash.exists_hash

/-- info: 'HedetniemiCompatible.compatible_join_top_iff_of_hasSharedHub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_join_top_iff_of_hasSharedHub

/-- info: 'HedetniemiCompatible.Compatible.join_top_of_hasSharedHub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compatible.join_top_of_hasSharedHub

/-- info: 'HedetniemiCompatible.Compatible.join_robust_of_hasSharedHub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compatible.join_robust_of_hasSharedHub

/-- info: 'HedetniemiCompatible.Compatible.not_hasSharedHub_of_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compatible.not_hasSharedHub_of_hom

/-- info: 'GraphCity.ConeCode.colorGraph_four_join_top_colorable_of_colorable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.ConeCode.colorGraph_four_join_top_colorable_of_colorable

/-- info: 'GraphCity.Selector.HasSharedHub.hasSelector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Selector.HasSharedHub.hasSelector

/-- info: 'GraphCity.Selector.hasSelector_sum_of_hasSharedHub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Selector.hasSelector_sum_of_hasSharedHub

/-- info: 'GraphCity.Selector.hasSharedHub_fiveCycleHub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Selector.hasSharedHub_fiveCycleHub

/-- info: 'GraphCity.Selector.neighborSet_fiveCycleHub_colorable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Selector.neighborSet_fiveCycleHub_colorable

/-- info: 'GraphCity.Konig.exists_cover_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Konig.exists_cover_matching

/-- info: 'GraphCity.exists_finset_forall_le_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.exists_finset_forall_le_degree

/-- info: 'GraphCity.exists_finset_mul_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.exists_finset_mul_card_le

/-- info: 'GraphCity.CliqueJoin.exists_clique_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.CliqueJoin.exists_clique_join

/-- info: 'HedetniemiCompatible.compatible_of_sq_card_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_sq_card_sub_le

/-- info: 'HedetniemiCompatible.compatible_of_card_le_add_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_card_le_add_two

/-- info: 'HedetniemiCompatible.compatible_of_sq_card_edgeFinset_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_sq_card_edgeFinset_sub_le

/-- info: 'HedetniemiCompatible.compatible_of_card_edgeFinset_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_card_edgeFinset_lt

/-- info: 'HedetniemiCompatible.exists_critical_pinnedIncompatible_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_critical_pinnedIncompatible_card_le

/-- info: 'HedetniemiCompatible.exists_not_compatible_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_not_compatible_card_le

/-- info: 'HedetniemiCompatible.compatible_of_sq_card_compl_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_sq_card_compl_le

/-- info: 'HedetniemiCompatible.compatible_of_card_turanGraph_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_card_turanGraph_lt

/-- info: 'HedetniemiCompatible.compatible_of_sq_card_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_sq_card_lt

/-- info: 'HedetniemiCompatible.Conjectures.LinearExcessStatement.edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Conjectures.LinearExcessStatement.edges

/-- info: 'GraphCity.RandomOrder.exists_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.RandomOrder.exists_cover

/-- info: 'GraphCity.ConeCode.colorGraph_join_top_colorable_of_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.ConeCode.colorGraph_join_top_colorable_of_order

/-- info: 'GraphCity.Kneser.not_colorable_stableKneser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Kneser.not_colorable_stableKneser

/-- info: 'GraphCity.Kneser.exists_isWide_not_colorable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Kneser.exists_isWide_not_colorable

/-- info: 'GraphCity.WideFactor.chromaticNumber_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.WideFactor.chromaticNumber_factor

/-- info: 'GraphCity.WideFactor.product_factor_colorable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.WideFactor.product_factor_colorable

/-- info: 'HedetniemiCompatible.compatible_join_top_of_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_join_top_of_order

/-- info: 'HedetniemiCompatible.compatible_of_clique_join_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_clique_join_order

/-- info: 'HedetniemiCompatible.not_compatible_join_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_compatible_join_factor

/-- info: 'HedetniemiCompatible.exists_not_compatible_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_not_compatible_of_le

/-- info: 'HedetniemiCompatible.exists_not_compatible_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_not_compatible_explicit

/-- info: 'HedetniemiCompatible.not_compatible_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_compatible_sum

/-- info: 'HedetniemiCompatible.exists_not_compatible_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_not_compatible_card_eq

/-- info: 'HedetniemiCompatible.exists_not_compatible_card_edgeFinset_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_not_compatible_card_edgeFinset_eq

/-- info: 'GraphCity.PairCayley.odd_girth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.PairCayley.odd_girth

/-- info: 'GraphCity.Fractional.card_mul_card_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Fractional.card_mul_card_lt

/-- info: 'GraphCity.Fractional.card_le_indepNum_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Fractional.card_le_indepNum_mul

/-- info: 'GraphCity.Fractional.chromaticNumber_blowup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Fractional.chromaticNumber_blowup

/-- info: 'GraphCity.IsDegenerate.colorable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.IsDegenerate.colorable

/-- info: 'GraphCity.Degenerate.exists_isDegenerate_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Degenerate.exists_isDegenerate_hom

/-- info: 'GraphCity.WideFactor.eliminationWidthLE_join_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.WideFactor.eliminationWidthLE_join_factor

/-- info: 'HedetniemiCompatible.compatible_of_lt_minDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_lt_minDegree

/-- info: 'HedetniemiCompatible.compatible_of_forall_card_edges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_forall_card_edges_le

/-- info: 'HedetniemiCompatible.compatible_of_heawood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_heawood

/-- info: 'HedetniemiCompatible.exists_not_compatible_vertexTransitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_not_compatible_vertexTransitive

/-- info: 'HedetniemiCompatible.exists_isDegenerate_not_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_isDegenerate_not_compatible

/-- info: 'HedetniemiCompatible.exists_not_compatible_eliminationWidth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_not_compatible_eliminationWidth

/-- info: 'HedetniemiCompatible.Conjectures.not_treewidthStatement_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Conjectures.not_treewidthStatement_two

/-- info: 'GraphCity.Touching.colorGraph_colorable_of_weight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.Touching.colorGraph_colorable_of_weight_le

/-- info: 'GraphCity.WalkMixing.abs_cut_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.WalkMixing.abs_cut_sub_le

/-- info: 'GraphCity.WalkMixing.le_cut_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.WalkMixing.le_cut_compl

/-- info: 'GraphCity.WalkMixing.vol_le_of_cut_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.WalkMixing.vol_le_of_cut_eq_zero

/-- info: 'GraphCity.CliqueBlowup.exists_blowup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.CliqueBlowup.exists_blowup

/-- info: 'GraphCity.RandomCayley.exists_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.RandomCayley.exists_generators

/-- info: 'GraphCity.HoffmanTight.IsHoffmanWeight.le_of_colorable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.HoffmanTight.IsHoffmanWeight.le_of_colorable

/-- info: 'GraphCity.HoffmanTight.exists_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GraphCity.HoffmanTight.exists_tight

/-- info: 'HedetniemiCompatible.compatible_of_weight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_weight_le

/-- info: 'HedetniemiCompatible.compatible_of_card_neighbors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_card_neighbors

/-- info: 'HedetniemiCompatible.compatible_of_expansion_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_expansion_factor

/-- info: 'HedetniemiCompatible.compatible_of_walkEigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_walkEigenvalue

/-- info: 'HedetniemiCompatible.compatible_of_walkEigenvalue_adjMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_walkEigenvalue_adjMatrix

/-- info: 'HedetniemiCompatible.compatible_of_spectralBound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_spectralBound_le

/-- info: 'HedetniemiCompatible.compatible_of_bijumbled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_bijumbled

/-- info: 'HedetniemiCompatible.exists_not_compatible_expander' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_not_compatible_expander

/-- info: 'HedetniemiCompatible.exists_not_compatible_hoffman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_not_compatible_hoffman

/-- info: 'HedetniemiCompatible.compatible_iff_extensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_iff_extensions

/-- info: 'HedetniemiCompatible.compatible_of_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_lists

/-- info: 'HedetniemiCompatible.compatible_of_list_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_list_tests

/-- info: 'HedetniemiCompatible.compatible_of_list_touching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_list_touching

/-- info: 'HedetniemiCompatible.compatible_join_of_partialSelector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_join_of_partialSelector

/-- info: 'HedetniemiCompatible.compatible_join_four_of_partialSelector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_join_four_of_partialSelector

/-- info: 'HedetniemiCompatible.Compatible.join_partial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compatible.join_partial

/-- info: 'HedetniemiCompatible.Compatible.not_isWide_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compatible.not_isWide_five

/-- info: 'HedetniemiCompatible.Compatible.exists_walk_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compatible.exists_walk_seven

/-- info: 'HedetniemiCompatible.Compatible.exists_walk_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compatible.exists_walk_five

/-- info: 'HedetniemiCompatible.not_compatible_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_compatible_of_local

/-- info: 'HedetniemiCompatible.exists_not_compatible_isWide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_not_compatible_isWide

/-- info: 'HedetniemiCompatible.compatible_of_replacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_replacement

/-- info: 'HedetniemiCompatible.exists_large_girth_compatible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_large_girth_compatible_iff

/-- info: 'HedetniemiCompatible.exists_not_compatible_large_girth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_not_compatible_large_girth

/-- info: 'HedetniemiCompatible.compatible_sum_partner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_sum_partner

/-- info: 'HedetniemiCompatible.exists_connected_compatible_critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_connected_compatible_critical

/-- info: 'HedetniemiCompatible.tendsto_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tendsto_compatible

/-- info: 'HedetniemiCompatible.tendsto_persistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tendsto_persistent

/-- info: 'HedetniemiCompatible.compatible_iff_persistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_iff_persistent

/-- info: 'HedetniemiCompatible.compatible_iff_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_iff_orders

/-- info: 'HedetniemiCompatible.compatible_iff_exists_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_iff_exists_tree

/-- info: 'HedetniemiCompatible.exists_small_partner_of_not_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_small_partner_of_not_compatible

/-- info: 'HedetniemiCompatible.exists_same_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_same_tests

/-- info: 'HedetniemiCompatible.exists_large_partners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_large_partners

/-- info: 'HedetniemiCompatible.tfae_kneser_deletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tfae_kneser_deletion

/-- info: 'HedetniemiCompatible.compatible_induce_kneser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_induce_kneser

/-- info: 'HedetniemiCompatible.compatible_stableKneser_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_stableKneser_two

/-- info: 'HedetniemiCompatible.hasTouchingFamily_disjointness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasTouchingFamily_disjointness

/-- info: 'HedetniemiCompatible.hasTouchingFamily_of_threeSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasTouchingFamily_of_threeSets

/-- info: 'HedetniemiCompatible.compatible_of_threeSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_threeSets

/-- info: 'HedetniemiCompatible.compatible_join_of_threeSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_join_of_threeSets

/-- info: 'HedetniemiCompatible.Conjectures.compatible_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Conjectures.compatible_compl

/-- info: 'HedetniemiCompatible.compatible_of_endomorphisms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_endomorphisms

/-- info: 'HedetniemiCompatible.compatible_of_vertexTransitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_vertexTransitive

/-- info: 'HedetniemiCompatible.compatible_of_circularClique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_of_circularClique

/-- info: 'HedetniemiCompatible.chromaticNumber_circularClique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms chromaticNumber_circularClique

/-- info: 'HedetniemiCompatible.compatible_circularClique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_circularClique

/-- info: 'HedetniemiCompatible.compatible_lineGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_lineGraph

/-- info: 'HedetniemiCompatible.compatible_lineGraph_of_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_lineGraph_of_regular

/-- info: 'HedetniemiCompatible.persistent_product_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms persistent_product_iff

/-- info: 'HedetniemiCompatible.compatible_product_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compatible_product_iff

/-- info: 'HedetniemiCompatible.persistent_sum_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms persistent_sum_iff

/-- info: 'HedetniemiCompatible.exists_not_compatible_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_not_compatible_free

/-- info: 'HedetniemiCompatible.exists_not_compatible_isIndContained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_not_compatible_isIndContained
